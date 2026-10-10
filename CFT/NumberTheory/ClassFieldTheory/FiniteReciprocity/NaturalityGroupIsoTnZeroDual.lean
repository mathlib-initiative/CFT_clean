/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.InvTopGroupIso


/-!
# Part 6: group-iso relabel-invariance of `tnZeroDual`

Final assembly (`class-formations-9-1-4-2-3-4`, delivering the deliverable of
`class-formations-9-1-4-2-3`): the group-iso naturality square of the
Tate–Nakayama duality iso
`tnZeroDual C c hC hγ : Ĥ⁰(G, Hom(ℤ,C)) ≅ (Ĥ²(G,ℤ))ᵛ` (`NakayamaMap.lean`),
under a group iso `e : G₁ ≃* G₂` with a compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂` and the transported cocycle
`c₁ := (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`.

## Main result

* `tnZeroDual_naturality_groupIso` — the square
  `(tateCohomologyGroupIso e (ihomRes e φ) 0).hom ≫ (tnZeroDual C₂ c₂ hC₂ hγ₂).hom
     = (tnZeroDual C₁ c₁ hC₁ hγ₁).hom ≫ charModuleTateZMap e 2`,
  consumed by `class-formations-9-1-4-2-5`.

The proof works at the level of character values via the explicit forward-value
formula `tnZeroDual_hom_apply` (`qModAddCircleEquiv ∘ zmodQZ ∘ invTop ∘ eqToHom ∘
nakayamaPairing`).  It pastes together the pairing-level group-iso relabel
`nakayamaPairing_zrep_compatiblePair_groupIso` (the content of the
`nakayamaAdjoint` group-iso naturality, `-2-3-2`) and the invariant-map/residue
compatibility `invTop_naturality_groupIso` (`-2-3-3-2`); the torsion/character
bookkeeping is already baked into `tnZeroDual_hom_apply`.

*Location note.*  Although `-2-3` asks for the lemma in `NaturalityGroupIso.lean`,
the `invTop` group-iso naturality (`invTop_naturality_groupIso`) lands in
`InvTopGroupIso.lean`, which is *downstream* of `NaturalityGroupIso.lean`
(via `TateCohomology.InvGroupIso`).  Placing the assembly there would create an
import cycle, so it lives in this small companion module that imports the whole
finrec group-iso stack.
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
noncomputable local instance instFintypeOfFiniteNaturalityGroupIsoTnZeroDual (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
  [DecidableEq G₁] [DecidableEq G₂]
variable (e : G₁ ≃* G₂) {C₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁}
  (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

omit [DecidableEq G₁] [DecidableEq G₂] in
/-- **`zmodQZ`/residue-cast compatibility.**  The scaled inclusions
`zmodQZ : ZMod (#Gᵢ) ↪ ℚ/ℤ` agree across the residue cast `zmodCastCard e.symm`
induced by `#G₁ = #G₂`: `zmodQZ_{G₁} ∘ zmodCastCard e.symm = zmodQZ_{G₂}`.  Both
send the residue `(k : ℤ)` to `(k / #G) mod ℤ`, and `#G₁ = #G₂`. -/
-- blueprint.tex thm:finrec-nakayama-map (χ(σ) ∈ (1/#G)ℤ/ℤ transports canonically, #G₁ = #G₂)
lemma zmodQZ_zmodCastCard (z : ZMod (Nat.card G₂)) :
    zmodQZ (G := G₁) ((zmodCastCard e.symm).hom z) = zmodQZ (G := G₂) z := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  rw [zmodCastCard_intCast, zmodQZ_intCast, zmodQZ_intCast, card_eq_of_groupIso e]

/-- **finrec-9-1-4-2-3-4 — group-iso relabel-invariance of `tnZeroDual`.**  The
Tate–Nakayama duality iso `tnZeroDual C c hC hγ : Ĥ⁰(G, Hom(ℤ,C)) ≅ (Ĥ²(G,ℤ))ᵛ`
relabels across a group iso `e : G₁ ≃* G₂` (with compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂` and transported cocycle
`c₁ = (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`): the domain relabel
`tateCohomologyGroupIso e (ihomRes e φ) 0` of `Ĥ⁰(G,Hom(ℤ,C))` composed with the
`G₂` iso equals the `G₁` iso composed with the Pontryagin-dual relabel
`charModuleTateZMap e 2` of `(Ĥ²(G,ℤ))ᵛ`.

Proof: element-wise on character values via `tnZeroDual_hom_apply`; the pairing
relabel `nakayamaPairing_zrep_compatiblePair_groupIso` cancels the two domain
relabels, and `invTop_naturality_groupIso` + `zmodQZ_zmodCastCard` handle the
invariant-map/residue-cast bookkeeping.  Consumed by `class-formations-9-1-4-2-5`. -/
-- blueprint.tex thm:finrec-nakayama-map (group-iso relabel-invariance of tnZeroDual)
lemma tnZeroDual_naturality_groupIso
    (c₂ : cocycles₂ C₂)
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂))) :
    (tateCohomologyGroupIso e (ihomRes e φ) 0).hom ≫ (tnZeroDual C₂ c₂ hC₂ hγ₂).hom
      = (tnZeroDual C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂)
            hC₁ hγ₁).hom
          ≫ charModuleTateZMap e 2 := by
  refine ModuleCat.hom_ext (LinearMap.ext (fun α => ?_))
  refine DFunLike.ext _ _ (fun β => ?_)
  -- Abbreviation for the transported cocycle.
  set c₁ := (groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂ with hc₁
  -- Character values at `β` on both sides via the forward-value formula
  -- `tnZeroDual_hom_apply` and the dual-relabel value `charModuleTateZMap_hom_apply`.
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    charModuleTateZMap_hom_apply, tnZeroDual_hom_apply, tnZeroDual_hom_apply]
  refine congrArg qModAddCircleEquiv ?_
  -- Degree/`eqToHom` naturality of the coefficient relabel `tateCohomologyIso…`
  -- (`0 + (2 - 0) ≡ 2` is definitional; commute the transport past the iso).
  have factD : ∀ (d : ℤ) (hd : d = 2)
      (y : tateCohomology C₂ d),
      (eqToHom (congrArg (tateCohomology C₁) hd)).hom
          ((TateCohomology.tateCohomologyIsoOfCompatiblePair e φ.symm d).hom.hom y)
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom.hom
            ((eqToHom (congrArg (tateCohomology C₂) hd)).hom y) := by
    rintro d rfl y
    simp
  -- α-factor identity: the domain relabel is the compatible-pair `inv`.
  have hA : (TateCohomology.tateCohomologyIsoOfCompatiblePair e (ihomRes e φ).symm 0).inv.hom α
      = (tateCohomologyGroupIso e (ihomRes e φ) 0).hom.hom α := by
    rw [tateCohomologyGroupIso, Iso.symm_hom]
  -- β-factor cancellation on the `Zrep` slot (index `2 - 0 ≡ 2`).
  have hB : (TateCohomology.tateCohomologyIsoOfCompatiblePair e
        (zrepCompatIso e).symm (2 - 0)).inv.hom
        ((tateZDualGroupIso e 2).hom.hom β) = β := by
    rw [tateZDualGroupIso_hom_eq]
    exact Iso.hom_inv_id_apply _ β
  -- Rewrite the whole `nakayamaPairing C₁` through the pairing-level relabel
  -- square, then evaluate the composite on the pure tensor.
  rw [nakayamaPairing_zrep_compatiblePair_groupIso e φ]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [hA, hB]
  -- Commute the degree `eqToHom` past the coefficient relabel (`factD`), apply
  -- the `invTop` naturality square, then the `zmodQZ`/residue compatibility.
  rw [factD (0 + (2 - 0)) (by norm_num),
      invTop_naturality_groupIso e C₂ c₂ C₁ φ hC₂ hγ₂ hC₁ hγ₁]
  exact (zmodQZ_zmodCastCard e _).symm

end ClassFieldTheory
