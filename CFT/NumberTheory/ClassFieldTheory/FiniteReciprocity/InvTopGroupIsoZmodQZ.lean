/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIsoTnZeroDual


/-!
# `ℚ/ℤ`-valued group-iso invariance of `zmodQZ ∘ invTop`

Change-of-group backbone of the residual `(G/U)/N ↔ G/U` collapse for
`invTop ∘ nakayamaPairing` (`dual-4-3-1-3-1-3-1-3`, feeding the finite-layer
pairing reconciliation `cf:nakayama-tate-profinite`).

Combining the two landed group-iso naturality inputs
* `invTop_naturality_groupIso` (`InvTopGroupIso.lean`) — the whole-group
  invariant map relabels by the residue cast `zmodCastCard e.symm`, and
* `zmodQZ_zmodCastCard` (`NaturalityGroupIsoTnZeroDual.lean`) — the scaled
  inclusions `zmodQZ : ZMod (#Gᵢ) ↪ ℚ/ℤ` agree across that residue cast,

the composite `ℚ/ℤ`-valued invariant `zmodQZ ∘ invTop` is *invariant* (not merely
natural) under a group iso `e : G₁ ≃* G₂` with compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂` and transported cocycle
`c₁ := (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`.  This is the exact backbone the
residual collapse consumes once the two `invTop` arguments have been identified
as transports of one another (see the collapse-assembly child of
`dual-4-3-1-3-1-3-1-3`).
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
noncomputable local instance instFintypeOfFiniteInvTopGroupIsoZmodQZ (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
variable (e : G₁ ≃* G₂)
variable (C₂ : Rep ℤ G₂) (c₂ : cocycles₂ C₂)
variable (C₁ : Rep ℤ G₁) (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)

/-- **`ℚ/ℤ`-valued group-iso invariance of `zmodQZ ∘ invTop` (degree `2`).**
For a group iso `e : G₁ ≃* G₂`, compatible coefficient iso
`φ : C₁ ≅ Rep.res e C₂`, and transported cocycle
`c₁ := (mapCocycles₂ e.toMonoidHom φ.inv).hom c₂`, the `ℚ/ℤ`-valued whole-group
invariant `zmodQZ ∘ invTop` is invariant under relabelling: applying it on the
`G₁` side to the relabel `(tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom x`
gives the same `ℚ/ℤ` value as applying it on the `G₂` side to `x`.

Immediate from `invTop_naturality_groupIso` (which supplies the residue cast
`zmodCastCard e.symm`) followed by `zmodQZ_zmodCastCard` (which absorbs it,
because `#G₁ = #G₂`).  This is the invariant-map/residue backbone of the residual
`(G/U)/N ↔ G/U` collapse (`dual-4-3-1-3-1-3-1-3`). -/
-- blueprint.tex tn:cup-delta-gamma (invTop, group-iso invariance of the ℚ/ℤ invariant)
theorem zmodQZ_invTop_naturality_groupIso
    (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂)))
    (x : ↥(tateCohomology C₂ 2)) :
    zmodQZ (G := G₁)
        (invTop C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁
          ((tateCohomologyIsoOfCompatiblePair e φ.symm 2).hom.hom x))
      = zmodQZ (G := G₂) (invTop C₂ c₂ hC₂ hγ₂ x) := by
  rw [invTop_naturality_groupIso e C₂ c₂ C₁ φ hC₂ hγ₂ hC₁ hγ₁]
  exact zmodQZ_zmodCastCard e _

end ClassFieldTheory
