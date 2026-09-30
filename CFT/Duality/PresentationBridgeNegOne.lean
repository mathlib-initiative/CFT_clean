/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerCompact
import CFT.ProfiniteCohomology.ModifiedHomologyZero

/-!
# Duality — single-complex presentation bridge at degree `i = -1`

This module states and proves the **homology-presentation half** of the
degree-`(-1)` finite-layer bridge (`dual-3-2-2-2-1-3-2-b-a`).  It relates, for a
*single* representation `M = Rep.quotientToInvariants (homRep A C) W`, the two presentations of
the degree-`(-1)` Tate cohomology used in the duality tower:

* the concrete `Zⁱ/Bⁱ` model consumed by `finiteLayerHomologyEquiv`
  (`ShortComplex.moduleCatHomologyIso` of `finiteLayerSc A C W (-1)`), and
* the `{}_N/I` modified-homology model
  `modifiedHomologyZeroIsoTateNegOne M`
  (`CFT/ProfiniteCohomology/ModifiedHomologyZero.lean`).

The identity proved says: for a norm-kernel representative `c : ↥(normKer M)`
whose `chainsIso₀`-transpose is the underlying vector of a concrete cocycle
`z : ↥(finiteLayerCycles A C W (-1))`, the class of `c` in
`modifiedHomologyZero M`, pushed through `modifiedHomologyZeroIsoTateNegOne M`
and then `finiteLayerHomologyEquiv`, equals the class `π z` of `z` in the
concrete `Z⁻¹/B⁻¹` quotient.

This contains **no** deflation content (no `deflNegTermMap`, no `(V,U)`
transition); it is purely the single-complex presentation identification.  The
proof runs the `moduleCatHomologyIso` naturality helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'` on cocycle representatives, using
that `tateComplexScNegOneIso M` has middle component `chainsIso₀ M` and that the
degree `-2 → -1 → 0` `homologyIsoSc'` is the identity.

Faithful to blueprint `profinite-cohom:homology-rk` / `dual:topological-pairing`.
-/

open CategoryTheory CFT.ProfiniteCohomology groupHomology

namespace CFT.Duality

/-- Module-local `Fintype` from `Finite` (replaces the blanket
`attribute [local instance] Fintype.ofFinite`; `TechDebt.md` rule-1 recipe). -/
private noncomputable local instance instFintypeOfFinitePresentationBridgeNegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (W : OpenNormalSubgroup G) [Finite (G ⧸ (W : Subgroup G))]

open ShortComplex

-- BUMP: A.1 — the `ModuleCat.comp_apply`/`moduleCatCyclesIso_inv_iCycles_apply` rewrites cross the
-- `↑S.moduleCatLeftHomologyData.K ≡ ↥(LinearMap.ker S.g.hom)` seam, which is `default`-only now
-- that `backward.isDefEq.respectTransparency` defaults to `true`.
set_option backward.isDefEq.respectTransparency false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local copy of the helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'`
(`CFT/ClassFormations/RestrictedDeflationNeg.lean`), re-derived here because that
file is not imported by this module.  It states that transporting a cocycle
class `mk z` back through `moduleCatHomologyIso.inv`, applying `homologyMap γ`,
and re-identifying via `moduleCatHomologyIso.hom` yields the class of `γ.τ₂` on
cocycles. -/
-- blueprint.tex profinite-cohom:homology-rk (concrete Zⁱ/Bⁱ description of homologyMap)
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat ℤ)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)))
      = S'.moduleCatLeftHomologyData.π.hom
          (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (S'.moduleCatLeftHomologyData.π.hom
            (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

-- blueprint.tex profinite-cohom:homology-rk (single-complex presentation bridge, general M)
-- BUMP: A.1 — `sc (-1)` vs `sc' (-2) (-1) 0` middle-term seam and the `ModuleCat.comp_apply`
-- rewrites through it are `default`-only defeqs.
set_option backward.isDefEq.respectTransparency false in
/-- **Abstract single-complex presentation bridge** for one representation `M` of a
*finite* group `H`.  For a norm-kernel representative `c : ↥(normKer M)` and a
degree-`(-1)` cocycle `z` whose underlying vector is `chainsIso₀`-transposed to
`c` (`hcz`), the class of `c` pushed through `modifiedHomologyZeroIsoTateNegOne M`
and `moduleCatHomologyIso` equals the class `π z`.

The key device is the bridge morphism `γ = tateComplexScNegOneIso.inv ≫
isoSc'.inv : normShortComplex M ⟶ (tateComplex M).sc (-1)`.  Composing the two
`homologyMap` factors of `modifiedHomologyZeroIsoTateNegOne` into `homologyMap γ`
by functoriality absorbs the `sc (-1)` vs `sc' (-2) (-1) 0` index mismatch, after
which `moduleCatHomologyIso_hom_homologyMap_mkQ'` reads the result off on
cocycle representatives (`γ.τ₂` is the identity on the shared middle term, so it
carries `c` to `z`). -/
-- Length (≈45 lines): necessary as a sequence of four named facts (`hchain`, `hτ`, `hz`, `key`)
-- feeding the reusable helper `moduleCatHomologyIso_hom_homologyMap_mkQ'`, which is already the
-- extracted general lemma. The only construction-shaped step is `key`, the unfolding of
-- `modifiedHomologyZeroIsoTateNegOne` into one `homologyMap γ` — that definition is now
-- `@[implicit_reducible]` (an iso composite), so no further extraction is warranted. The strategy
-- (functoriality of `homologyMap` absorbing the `sc`/`sc'` index mismatch) is direct, not circular.
private theorem presentationBridgeAux
    {H : Type} [Group H] [Finite H] (M : Rep ℤ H)
    (c : ↥(normKer M))
    (z : ↥(LinearMap.ker ((tateComplex M).sc (-1)).g.hom))
    (hcz : (tateComplexScNegOneIso M).hom.τ₂.hom z.val = c.val) :
    ((tateComplex M).sc (-1)).moduleCatHomologyIso.hom.hom
        ((modifiedHomologyZeroIsoTateNegOne M).hom.hom
          (@Submodule.Quotient.mk ℤ _ _ _ (normKer M).module _ c))
      = ((tateComplex M).sc (-1)).moduleCatLeftHomologyData.π.hom z := by
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  -- `c` lies in the kernel of the norm map `= (normShortComplex M).g`.
  have hc : c.val ∈ LinearMap.ker (normShortComplex M).g.hom := c.property
  -- The bridge morphism `γ : normShortComplex M ⟶ (tateComplex M).sc (-1)`.
  set γ : normShortComplex M ⟶ (tateComplex M).sc (-1) :=
      (tateComplexScNegOneIso M).inv ≫
        ((tateComplex M).isoSc' (-2) (-1) 0 hprev hnext).inv with hγ
  -- `chainsIso₀ = tateComplexScNegOneIso.τ₂` carries `c` back to `z` (from `hcz`).
  have hchain : (tateComplexScNegOneIso M).inv.τ₂.hom c.val = z.val := by
    rw [← hcz, ← ModuleCat.comp_apply, ← ShortComplex.comp_τ₂,
      (tateComplexScNegOneIso M).hom_inv_id, ShortComplex.id_τ₂, ModuleCat.id_apply]
  -- The index-bridge iso is the identity on the shared middle term, so `γ.τ₂ c = z`.
  have hτ : γ.τ₂.hom c.val = z.val := by
    rw [hγ, ShortComplex.comp_τ₂, ModuleCat.comp_apply, hchain]
    rfl
  -- `γ.τ₂ c` is a cocycle (it equals `z.val`).
  have hz : γ.τ₂.hom c.val ∈ LinearMap.ker ((tateComplex M).sc (-1)).g.hom := by
    rw [hτ]; exact z.property
  -- The class of `c` through `modifiedHomologyZeroIsoNormShortComplexH` is `π ⟨c, hc⟩`.
  have hstep1 :
      (modifiedHomologyZeroIsoNormShortComplexH M).hom.hom
          (@Submodule.Quotient.mk ℤ _ _ _ (normKer M).module _ c)
      = (normShortComplex M).moduleCatLeftHomologyData.π.hom
          (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom) := rfl
  -- Unfold the modified-homology iso into a single `homologyMap γ` on the
  -- representative, absorbing both `homologyMap` factors by functoriality.
  have key :
      (modifiedHomologyZeroIsoTateNegOne M).hom.hom
          (@Submodule.Quotient.mk ℤ _ _ _ (normKer M).module _ c)
      = (ShortComplex.homologyMap γ).hom
          ((normShortComplex M).moduleCatHomologyIso.inv.hom
            ((normShortComplex M).moduleCatLeftHomologyData.π.hom
              (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom))) := by
    simp only [modifiedHomologyZeroIsoTateNegOne, Iso.trans_hom, Iso.symm_hom,
      ModuleCat.comp_apply, ShortComplex.homologyMapIso_inv,
      HomologicalComplex.homologyIsoSc']
    rw [hstep1, hγ, ShortComplex.homologyMap_comp, ModuleCat.comp_apply]
    -- The remaining difference is only in the (irrelevant) `prev/next` proof terms
    -- carried by `isoSc'`.
    rfl
  rw [key,
    moduleCatHomologyIso_hom_homologyMap_mkQ' γ
      (⟨c.val, hc⟩ : LinearMap.ker (normShortComplex M).g.hom) hz]
  -- Both sides are `π` of the same cocycle (`γ.τ₂ c = z`).
  congr 1
  exact Subtype.ext hτ

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Finite (G ⧸ (W : Subgroup G))] in
-- blueprint.tex profinite-cohom:homology-rk (single-complex presentation bridge, i = -1)
/-- **Single-complex presentation bridge, degree `i = -1`** (`dual-3-2-2-2-1-3-2-b-a`).
For `M = Rep.quotientToInvariants (homRep A C) W`, a norm-kernel representative `c : ↥(normKer M)`
and a concrete cocycle `z : ↥(finiteLayerCycles A C W (-1))` whose underlying
vectors agree across `chainsIso₀ M`
(`(chainsIso₀ M).inv.hom c = z.val`), the class of `c` in `modifiedHomologyZero M`
pushed through `modifiedHomologyZeroIsoTateNegOne M` and then
`finiteLayerHomologyEquiv A C W (-1)` equals the class `π z` of `z` in the
concrete `Z⁻¹/B⁻¹` quotient `finiteLayerQuot A C W (-1)`.

This is the homology-presentation half of the parent bridge: it identifies the
`Zⁱ/Bⁱ` model with the `{}_N/I` model for ONE representation, with no deflation
`(V,U)` content. -/
theorem finiteLayerHomologyEquiv_modifiedHomologyZeroIsoTateNegOne
    (c : ↥(normKer (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))))
    (z : ↥(finiteLayerCycles A C W (-1)))
    (hcz : (tateComplexScNegOneIso
        (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))).hom.τ₂.hom z.val = c.val) :
    finiteLayerHomologyEquiv A C W (-1)
        ((modifiedHomologyZeroIsoTateNegOne
            (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))).hom
          (@Submodule.Quotient.mk ℤ _ _ _
            (normKer (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))).module _ c))
      = (finiteLayerSc A C W (-1)).moduleCatLeftHomologyData.π.hom z := by
  -- The abstract bridge `presentationBridgeAux` for `M = Rep.quotientToInvariants (homRep A C) W`
  -- gives the claim: `finiteLayerHomologyEquiv = moduleCatHomologyIso.hom`,
  -- `finiteLayerSc = (tateComplex M).sc (-1)` and the `Submodule.Quotient.mk`
  -- data all agree by definitional unfolding.
  exact presentationBridgeAux (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) c z hcz

end CFT.Duality
