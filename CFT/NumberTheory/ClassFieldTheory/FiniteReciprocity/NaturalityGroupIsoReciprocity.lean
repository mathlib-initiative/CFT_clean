/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIsoTnZeroDual


/-!
# Part 6: group-iso naturality of the Nakayama map `rhoNormQuot` / `reciprocityIso`

Final assembly (`class-formations-9-1-4-2-5`, delivering the deliverable of
`class-formations-9-1-4-2`): the group-iso relabel-invariance of the Nakayama
map `rho` / `rhoNormQuot` and hence of the reciprocity iso `reciprocityIso`.

Setting: a group isomorphism `e : G₁ ≃* G₂` of finite groups, a class module
`C₂ : Rep ℤ G₂` with fundamental cocycle `c₂` (`hC₂`, `hγ₂`), a coefficient
representation `C₁ : Rep ℤ G₁` with a compatible coefficient iso
`φ : C₁ ≅ Rep.res e.toMonoidHom C₂`, and the transported cocycle
`c₁ := (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂` with transported class-module /
fundamental-class facts `hC₁`, `hγ₁`.

This module *combines* the four per-factor group-iso naturalities of the
composite `rho = tnTargetDual.symm ≪≫ tnZeroDual.symm ≪≫ tateZeroEvalIso`:

* `tnTargetDual_naturality`                    (`class-formations-9-1-4-2-4`)
* `tnZeroDual_naturality_groupIso`             (`class-formations-9-1-4-2-3-4`)
* `tateZeroEvalIso_naturality_groupIso`        (`class-formations-9-1-4-2-2`)
* `tateCohomologyIsoNormQuotient_naturality_groupIso` (`class-formations-9-1-4-2-1`)

into the `rho`, `rhoNormQuot` and `reciprocityIso` squares.  It lives downstream
of `InvTopGroupIso` (via `NaturalityGroupIsoTnZeroDual`), as flagged by the
`-2-3-4` hand-off: it may not go in `NaturalityGroupIso.lean`, which is upstream
of `InvTopGroupIso`.

## Main results

* `rho_naturality_groupIso` — `(rho C₁).hom ≫ (tateCohomologyGroupIso e φ 0).hom
  = abMapModule e ≫ (rho C₂).hom`.
* `rhoNormQuot_naturality_groupIso` — `(rhoNormQuot C₁).hom ≫ cokernelNormTransport e φ
  = abMapModule e ≫ (rhoNormQuot C₂).hom`.
* `reciprocityIso_naturality_groupIso` — `(reciprocityIso C₁).hom ≫ abMapModule e
  = cokernelNormTransport e φ ≫ (reciprocityIso C₂).hom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
  TateCohomology TateCohomology groupCohomology

namespace ClassFieldTheory

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`,
-- which the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so
-- the statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling (idiom of
-- `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteNaturalityGroupIsoReciprocity (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
  [DecidableEq G₁] [DecidableEq G₂]
variable (e : G₁ ≃* G₂) {C₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁}
  (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

/-- **Group-iso naturality of the Nakayama map `rho`.**  For a group iso
`e : G₁ ≃* G₂` and compatible coefficient iso `φ : C₁ ≅ Rep.res e C₂` (with
transported cocycle `c₁ = (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`), the
Nakayama isos `rho : Gᵃᵇ ≅ Ĥ⁰(G,C)` relabel across `e`: the `Gᵃᵇ`-end
abelianization map `abMapModule e` and the `Ĥ⁰(G,C)`-end relabel
`tateCohomologyGroupIso e φ 0` intertwine `rho C₁` and `rho C₂`.

Proof: unfold `rho = tnTargetDual.symm ≪≫ tnZeroDual.symm ≪≫ tateZeroEvalIso` and
paste the three per-factor inverse-oriented squares
(`tnTargetDual_naturality`, `tnZeroDual_naturality_groupIso`,
`tateZeroEvalIso_naturality_groupIso`); the intermediate relabels
`charModuleTateZMap e 2` and `tateCohomologyGroupIso e (ihomRes e φ) 0` cancel
across the composite. -/
-- blueprint.tex thm:finrec-nakayama-map (group-iso naturality of the Nakayama map ρ)
theorem rho_naturality_groupIso
    (c₂ : cocycles₂ C₂)
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂))) :
    (rho C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁).hom
        ≫ (tateCohomologyGroupIso e φ 0).hom
      = abMapModule e ≫ (rho C₂ c₂ hC₂ hγ₂).hom := by
  set c₁ := (groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂ with hc₁
  -- Inverse-oriented `tnTargetDual` square (`-2-4`).
  have h4 : (tnTargetDual (G := G₁)).inv ≫ charModuleTateZMap e 2
      = abMapModule e ≫ (tnTargetDual (G := G₂)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact tnTargetDual_naturality e
  -- Inverse-oriented `tnZeroDual` square (`-2-3-4`).
  have h3 : (tnZeroDual C₁ c₁ hC₁ hγ₁).inv
        ≫ (tateCohomologyGroupIso e (ihomRes e φ) 0).hom
      = charModuleTateZMap e 2 ≫ (tnZeroDual C₂ c₂ hC₂ hγ₂).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact tnZeroDual_naturality_groupIso e φ c₂ hC₂ hγ₂ hC₁ hγ₁
  -- Inverse-oriented `tateZeroEvalIso` square (`-2-2`).
  have h2 : (tateCohomologyGroupIso e (ihomRes e φ) 0).hom ≫ (tateZeroEvalIso C₂).hom
      = (tateZeroEvalIso C₁).hom ≫ (tateCohomologyGroupIso e φ 0).hom := by
    rw [tateCohomologyGroupIso_hom, tateCohomologyGroupIso_hom, Iso.inv_comp_eq,
      ← Category.assoc, Iso.eq_comp_inv]
    exact tateZeroEvalIso_naturality_groupIso e φ
  -- Paste the three squares along the composite `rho`.
  simp only [rho, Iso.trans_hom, Iso.symm_hom]
  slice_lhs 3 4 => rw [← h2]
  slice_lhs 2 3 => rw [h3]
  slice_lhs 1 2 => rw [h4]
  simp only [Category.assoc]

/-- **Group-iso naturality of `rhoNormQuot`** (`ρ_G : Gᵃᵇ ≅ Cᴳ/N_G C`).  The
norm-quotient packaging of the Nakayama map relabels across `e`: the `Gᵃᵇ`-end
abelianization map `abMapModule e` and the norm-quotient transport
`cokernelNormTransport e φ` intertwine `rhoNormQuot C₁` and `rhoNormQuot C₂`.

Proof: `rhoNormQuot = rho ≫ tateCohomologyIsoNormQuotient`; splice the
`rho` square (`rho_naturality_groupIso`) with the norm-quotient-description
factor (`tateCohomologyIsoNormQuotient_naturality_groupIso`, `-2-1`), whose
shared `tateCohomologyGroupIso e φ 0` edge cancels. -/
-- blueprint.tex thm:finrec-nakayama-map (group-iso naturality of ρ_G : Gᵃᵇ ≅ Cᴳ/N_G C)
theorem rhoNormQuot_naturality_groupIso
    (c₂ : cocycles₂ C₂)
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂))) :
    (rhoNormQuot C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁).hom
        ≫ cokernelNormTransport e φ
      = abMapModule e ≫ (rhoNormQuot C₂ c₂ hC₂ hγ₂).hom := by
  simp only [rhoNormQuot, Iso.trans_hom, Category.assoc]
  rw [tateCohomologyIsoNormQuotient_naturality_groupIso e φ]
  slice_lhs 1 2 => rw [rho_naturality_groupIso e φ c₂ hC₂ hγ₂ hC₁ hγ₁]
  simp only [Category.assoc]

/-- **Group-iso naturality of the reciprocity iso `reciprocityIso = ρ⁻¹`.**  The
reciprocity iso `Cᴳ/N_G C ≅ Gᵃᵇ` relabels across `e`: the norm-quotient
transport `cokernelNormTransport e φ` and the abelianization map `abMapModule e`
intertwine `reciprocityIso C₁` and `reciprocityIso C₂`.

This is the deliverable of `class-formations-9-1-4-2`.  Proof: `reciprocityIso =
rhoNormQuot.symm`, so this is the inverse of `rhoNormQuot_naturality_groupIso`. -/
-- blueprint.tex def:finrec-rec (group-iso naturality of the reciprocity iso ρ⁻¹)
theorem reciprocityIso_naturality_groupIso
    (c₂ : cocycles₂ C₂)
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂))) :
    (reciprocityIso C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁).hom
        ≫ abMapModule e
      = cokernelNormTransport e φ
          ≫ (reciprocityIso C₂ c₂ hC₂ hγ₂).hom := by
  simp only [reciprocityIso, Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (rhoNormQuot_naturality_groupIso e φ c₂ hC₂ hγ₂ hC₁ hγ₁).symm

end ClassFieldTheory
