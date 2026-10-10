/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.InvGroupIso


/-!
# Change-of-group naturality of the whole-group invariant map `invTop`

Let `e : G₁ ≃* G₂` be an isomorphism of finite groups, `C₂ : Rep ℤ G₂` a class
module with fundamental cocycle `c₂`, `C₁ : Rep ℤ G₁` with a compatible
coefficient iso `φ : C₁ ≅ Rep.res e C₂`, and
`c₁ := splittingCocycleRelabel e C₂ c₂ C₁ φ` the transported cocycle.

The whole-group invariant map
`invTop C c hC hγ : Ĥ²(G, C) ≃+ ZMod (#G)`
(`CFT/FiniteReciprocity/NakayamaMap.lean`) is the `H = ⊤` instance of
`TateCohomology.inv` transported through the full-subgroup restriction iso
`tateCohomologyResTopIso C 2 : Ĥ²(⊤, res C) ≅ Ĥ²(G, C)` and the identification
`#⊤ = #G`.

This file records:

* `tateCohomologyResTopIso_naturality` — the change-of-group naturality square
  of `tateCohomologyResTopIso` under `e`: the degree-`n` relabel
  `Ĥⁿ(⊤, res C₂) ≅ Ĥⁿ(⊤, res C₁)` (via `splittingTopEquiv e`, `resTopRelabel`)
  and the whole-group relabel `Ĥⁿ(G₂, C₂) ≅ Ĥⁿ(G₁, C₁)` (via `e`, `φ.symm`)
  intertwine `tateCohomologyResTopIso C₁ n` with `tateCohomologyResTopIso C₂ n`.
  Proved from the composition clause `tateCohomologyIsoOfCompatiblePair_trans`
  plus `_congr_group` (the two composite group isos `G₁ → ⊤_{G₂}` agree).

* `invTop_naturality` — the concrete final deliverable: the degree-`2` whole-group
  relabel `Ĥ²(G₂, C₂) ≅ Ĥ²(G₁, C₁)` and the residue cast
  `ZMod (#G₂) → ZMod (#G₁)` intertwine `invTop C₂ c₂` with `invTop C₁ c₁`.
  Assembled from `tateCohomologyResTopIso_naturality`, the sibling
  `inv_top_naturality`, and the `#⊤ᵢ = #Gᵢ` residue-cast coherence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology
open TateCohomology TateCohomology

namespace ClassFieldTheory

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance. The source carried a file-level `attribute [local instance] Fintype.ofFinite`,
-- which the port standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so
-- the statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling (idiom of
-- `CFT/FiniteReciprocity/NakayamaMap.lean`).
noncomputable local instance instFintypeOfFiniteInvTopGroupIso (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

omit [DecidableEq G₁] [DecidableEq G₂] in
set_option backward.isDefEq.respectTransparency false in
/-- **Change-of-group naturality of the full-subgroup restriction iso.**
The `⊤`-restricted relabel `tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
(resTopRelabel e φ.symm) n : Ĥⁿ(⊤, res C₂) ≅ Ĥⁿ(⊤, res C₁)` and the whole-group
relabel `tateCohomologyIsoOfCompatiblePair e φ.symm n : Ĥⁿ(G₂, C₂) ≅ Ĥⁿ(G₁, C₁)`
intertwine the two full-subgroup restriction isos `tateCohomologyResTopIso Cᵢ n`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20), change-of-group naturality (H = ⊤)
theorem tateCohomologyResTopIso_naturality (n : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) (resTopRelabel e φ.symm) n).hom
        ≫ (TateCohomology.tateCohomologyResTopIso C₁ n).hom
      = (TateCohomology.tateCohomologyResTopIso C₂ n).hom
          ≫ (tateCohomologyIsoOfCompatiblePair e φ.symm n).hom := by
  -- The two full-subgroup restriction isos, unfolded to compatible pairs.
  have hL := tateCohomologyIsoOfCompatiblePair_trans
    (Subgroup.topEquiv (G := G₁)).symm (splittingTopEquiv e)
    (TateCohomology.resTopCompIso C₁) (resTopRelabel e φ.symm) n
  have hR := tateCohomologyIsoOfCompatiblePair_trans
    e (Subgroup.topEquiv (G := G₂)).symm φ.symm (TateCohomology.resTopCompIso C₂) n
  -- The two composite group isos `G₁ → ⊤_{G₂}` coincide.
  have he : (Subgroup.topEquiv (G := G₁)).symm.trans (splittingTopEquiv e)
      = e.trans (Subgroup.topEquiv (G := G₂)).symm := by
    ext x
    simp [splittingTopEquiv]
  -- Conclude by rewriting both sides via `trans`, then `congr_group`.
  have key :
      tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e) (resTopRelabel e φ.symm) n
          ≪≫ TateCohomology.tateCohomologyResTopIso C₁ n
        = TateCohomology.tateCohomologyResTopIso C₂ n
            ≪≫ tateCohomologyIsoOfCompatiblePair e φ.symm n := by
    rw [TateCohomology.tateCohomologyResTopIso, TateCohomology.tateCohomologyResTopIso]
    rw [← hL, ← hR]
    refine tateCohomologyIsoOfCompatiblePair_congr_group _ _ n he ?_
    simp only [Iso.trans_hom, Iso.refl_hom, Rep.hom_comp_toLinearMap,
      Rep.hom_id]
    simp only [TateCohomology.resTopCompIso]
    rfl
  have := congrArg Iso.hom key
  simpa only [Iso.trans_hom] using this

/-- Residue-cast helper: the `#⊤ = #G` transport `AddEquiv.refl` sends the residue
`(a : ℤ) : ZMod (#⊤)` to `(a : ℤ) : ZMod (#G)`. -/
lemma castTop_intCast {n m : ℕ} (h : n = m) (a : ℤ) :
    (h ▸ AddEquiv.refl (ZMod n) : ZMod n ≃+ ZMod m) (a : ZMod n) = (a : ZMod m) := by
  subst h; rfl

section InvTopApply

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

omit [Finite G] [DecidableEq G] in
/-- The `#⊤ = #G` transport `AddEquiv.refl` agrees with the residue cast
`zmodCastCard (Subgroup.topEquiv G) : ZMod (#⊤) → ZMod (#G)`. -/
lemma castTop_eq_zmodCastCard
    (h : Nat.card ↥(⊤ : Subgroup G) = Nat.card G)
    (z : ZMod (Nat.card ↥(⊤ : Subgroup G))) :
    (h ▸ AddEquiv.refl (ZMod (Nat.card ↥(⊤ : Subgroup G)))
        : ZMod (Nat.card ↥(⊤ : Subgroup G)) ≃+ ZMod (Nat.card G)) z
      = (zmodCastCard (Subgroup.topEquiv (G := G))).hom z := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  rw [castTop_intCast, zmodCastCard_intCast]

/-- **Unfolding of `invTop`.**  The whole-group invariant map applied to `y`
equals the residue cast `zmodCastCard (Subgroup.topEquiv G)` of the subgroup
invariant map `inv C c hC hγ ⊤` at the `⊤`-restricted class
`(tateCohomologyResTopIso C 2).inv.hom y`. -/
lemma invTop_apply (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (y : ↥(tateCohomology C 2)) :
    invTop C c hC hγ y
      = (zmodCastCard (Subgroup.topEquiv (G := G))).hom
          (inv C c hC hγ ⊤ ((TateCohomology.tateCohomologyResTopIso C 2).inv.hom y)) := by
  rw [invTop_apply_ringEquivCongr]
  generalize inv C c hC hγ ⊤ ((TateCohomology.tateCohomologyResTopIso C 2).inv.hom y) = z
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, zmodCastCard_intCast]

end InvTopApply

/-- **Change-of-group naturality of the whole-group invariant map `invTop` at
degree `2`.**  The degree-`2` whole-group relabel `Ĥ²(G₂, C₂) ≅ Ĥ²(G₁, C₁)`
(`tateCohomologyIsoOfCompatiblePair e φ.symm 2`) and the residue cast
`ZMod (#G₂) → ZMod (#G₁)` (`zmodCastCard e.symm`) intertwine `invTop C₂ c₂` with
`invTop C₁ c₁`. -/
-- blueprint.tex tn:cup-delta-gamma (invTop, change-of-group naturality)
theorem invTop_naturality
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ)))
    (x : ↥(tateCohomology C₂ 2)) :
    invTop C₁ (splittingCocycleRelabel e C₂ c₂ C₁ φ) hC₁ hγ₁
        ((tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom.hom x)
      = (zmodCastCard e.symm).hom (invTop C₂ c₂ hC₂ hγ₂ x) := by
  classical
  set x' := (TateCohomology.tateCohomologyResTopIso C₂ 2).inv.hom x with hx'
  -- The `inv`-square naturality (`⊤`-restricted restriction relabel).
  have hinvsquare :
      (TateCohomology.tateCohomologyResTopIso C₁ 2).inv.hom
            ((tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom.hom x)
        = (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
              (resTopRelabel e φ.symm) 2).hom.hom x' := by
    have hsq := tateCohomologyResTopIso_naturality e C₂ C₁ φ 2
    have hsq' :
        (tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom
            ≫ (TateCohomology.tateCohomologyResTopIso C₁ 2).inv
          = (TateCohomology.tateCohomologyResTopIso C₂ 2).inv
              ≫ (tateCohomologyIsoOfCompatiblePair (splittingTopEquiv e)
                  (resTopRelabel e φ.symm) 2).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hsq.symm
    have := congrArg (fun m => m.hom x) hsq'
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
  -- Sibling: `inv` naturality at `H = ⊤`.
  have hsib := inv_top_naturality e C₂ c₂ C₁ φ hC₂ hγ₂ hC₁ hγ₁ x'
  -- Unfold both `invTop`s to `zmodCastCard ∘ inv ⊤ ∘ (resTopIso).inv`.
  simp only [invTop_apply]
  rw [hinvsquare, hsib]
  -- Residue-cast coherence: `#⊤ᵢ = #Gᵢ` transports and `zmodCastCard` casts commute.
  generalize inv C₂ c₂ hC₂ hγ₂ ⊤ x' = v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
  rw [zmodCastCard_intCast, zmodCastCard_intCast, zmodCastCard_intCast, zmodCastCard_intCast]

/-- **`invTop` compatibility with the group iso `e` (consumer-facing form).**
Consumer-facing packaging of `invTop_naturality` for the codomain-side
bookkeeping of `tnZeroDual` (`class-formations-9-1-4-2-3-4`).  The transported
cocycle is written explicitly as `c₁ = (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`
(this is `splittingCocycleRelabel e C₂ c₂ C₁ φ` by definition), and the
`ZMod (#G₁) = ZMod (#G₂)` identification is the residue cast `zmodCastCard e.symm`
(the canonical map induced by `#G₁ = #G₂`, `Nat.card_congr e.toEquiv`).

The naturality square reads: relabelling `x : Ĥ²(G₂, C₂)` to `Ĥ²(G₁, C₁)` via
`tateCohomologyIsoOfCompatiblePair e φ.symm 2` and applying `invTop` for `G₁`
equals applying `invTop` for `G₂` and casting the residue `ZMod (#G₂) → ZMod (#G₁)`. -/
-- blueprint.tex tn:cup-delta-gamma (invTop, change-of-group naturality; packaged for tnZeroDual)
theorem invTop_naturality_groupIso
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂)))
    (x : ↥(tateCohomology C₂ 2)) :
    invTop C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁
        ((tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom.hom x)
      = (zmodCastCard e.symm).hom (invTop C₂ c₂ hC₂ hγ₂ x) :=
  invTop_naturality e C₂ c₂ C₁ φ hC₂ hγ₂ hC₁ hγ₁ x


end ClassFieldTheory
