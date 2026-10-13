/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# For Mathlib: homology maps in the explicit module presentation

Staged for a Mathlib PR (not yet opened).  Target:
`Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean`, next to `moduleCatHomologyIso`.

Mathlib presents the homology of a short complex `S` of modules as
`LinearMap.ker S.g ⧸ LinearMap.range S.moduleCatToCycles` (`moduleCatLeftHomologyData`,
`moduleCatHomologyIso`) but gives no description of `homologyMap φ` in that presentation.
This file supplies it: `φ.τ₂` restricts to the kernels (`moduleCatCyclesMap φ`), the
restriction descends to the quotients (`moduleCatHomologyMap φ`), and the resulting
`LeftHomologyMapData` (`moduleCatLeftHomologyMapData φ`) gives the square
`homologyMap_comp_moduleCatHomologyIso_hom`. Element-wise, `homologyMap φ` sends the class of a
cycle `z` to the class of `φ.τ₂ z` (`moduleCatHomologyIso_hom_homologyMap_mkQ`, and
`moduleCatHomologyIso_hom_homologyMap_π` with the classes written through
`moduleCatLeftHomologyData.π`).

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

namespace CategoryTheory.ShortComplex

variable {R : Type*} [Ring R] {S₁ S₂ : ShortComplex (ModuleCat R)} (φ : S₁ ⟶ S₂)

@[simp]
lemma moduleCatToCycles_apply_coe (S : ShortComplex (ModuleCat R)) (x : S.X₁) :
    (S.moduleCatToCycles x : S.X₂) = S.f.hom x :=
  LinearMap.codRestrict_apply ..

/-- The map `ker S₁.g → ker S₂.g` induced by a morphism `φ : S₁ ⟶ S₂` of short complexes of
modules (the restriction of `φ.τ₂`). -/
def moduleCatCyclesMap : LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
  φ.τ₂.hom.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congr($(φ.comm₂₃).hom x)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hx,
      map_zero] at h
    exact h

@[simp]
lemma moduleCatCyclesMap_apply_coe (x : LinearMap.ker S₁.g.hom) :
    (moduleCatCyclesMap φ x : S₂.X₂) = φ.τ₂.hom x :=
  LinearMap.coe_restrict_apply _ x

lemma moduleCatCyclesMap_comp_moduleCatToCycles :
    moduleCatCyclesMap φ ∘ₗ S₁.moduleCatToCycles = S₂.moduleCatToCycles ∘ₗ φ.τ₁.hom := by
  ext y
  simp only [LinearMap.comp_apply, moduleCatCyclesMap_apply_coe, moduleCatToCycles_apply_coe]
  have h := congr($(φ.comm₁₂).hom y)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h.symm

lemma moduleCatToCycles_range_le_comap :
    LinearMap.range S₁.moduleCatToCycles ≤
      (LinearMap.range S₂.moduleCatToCycles).comap (moduleCatCyclesMap φ) := by
  intro c hc
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hc
  rw [Submodule.mem_comap, ← LinearMap.comp_apply, moduleCatCyclesMap_comp_moduleCatToCycles,
    LinearMap.comp_apply]
  exact LinearMap.mem_range_self _ _

/-- The map `ker S₁.g ⧸ im S₁.f → ker S₂.g ⧸ im S₂.f` induced by a morphism `φ : S₁ ⟶ S₂` of
short complexes of modules: `homologyMap φ` in the presentation `moduleCatHomologyIso`
(`homologyMap_comp_moduleCatHomologyIso_hom`). -/
def moduleCatHomologyMap :
    (LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) →ₗ[R]
      (LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) :=
  Submodule.mapQ _ _ (moduleCatCyclesMap φ) (moduleCatToCycles_range_le_comap φ)

@[simp]
lemma moduleCatHomologyMap_mk (x : LinearMap.ker S₁.g.hom) :
    moduleCatHomologyMap φ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (moduleCatCyclesMap φ x) :=
  rfl

/-- The left homology map data of `φ : S₁ ⟶ S₂` on the explicit module presentations
`moduleCatLeftHomologyData`. -/
def moduleCatLeftHomologyMapData :
    LeftHomologyMapData φ S₁.moduleCatLeftHomologyData S₂.moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (moduleCatCyclesMap φ)
  φH := ModuleCat.ofHom (moduleCatHomologyMap φ)
  commi := rfl
  commf' := ModuleCat.hom_ext (moduleCatCyclesMap_comp_moduleCatToCycles φ)
  commπ := rfl

@[simp]
lemma moduleCatLeftHomologyMapData_φH :
    (moduleCatLeftHomologyMapData φ).φH = ModuleCat.ofHom (moduleCatHomologyMap φ) :=
  rfl

-- The statement composes `moduleCatHomologyIso.hom` (target `moduleCatLeftHomologyData.H`) with a
-- morphism out of `ker ⧸ range`; matching them needs Mathlib's plain-`def`
-- `moduleCatLeftHomologyData` to unfold its `.H` carrier. Tagging it `[local implicit_reducible]`
-- (a Lean-stdlib transparency attribute) unfolds `.H` at *implicit* transparency, so the terminal
-- `rw` finds its pattern and closes -- replacing the global
-- `backward.isDefEq.respectTransparency` escape hatch with a targeted, local, upstream-accepted
-- seam (`cause: upstream`; load-bearing: without it the final `rw` leaves unsolved goals).
attribute [local implicit_reducible] moduleCatLeftHomologyData in
/-- `homologyMap φ` in the explicit module presentation `moduleCatHomologyIso`. -/
@[reassoc]
lemma homologyMap_comp_moduleCatHomologyIso_hom :
    homologyMap φ ≫ S₂.moduleCatHomologyIso.hom =
      S₁.moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (moduleCatHomologyMap φ) := by
  rw [← moduleCatLeftHomologyMapData_φH, moduleCatHomologyIso, moduleCatHomologyIso,
    LeftHomologyMapData.homologyMap_comm]

-- The statement feeds `Submodule.Quotient.mk z : ker ⧸ range` to `moduleCatHomologyIso.inv`
-- (domain `moduleCatLeftHomologyData.H`) and the proof feeds `z : ker S₁.g` to
-- `moduleCatCyclesIso.inv` (domain `moduleCatLeftHomologyData.K`): matching the carriers needs
-- Mathlib's plain-`def` `moduleCatLeftHomologyData` to unfold. The same `[local
-- implicit_reducible]` seam unfolds `.H`/`.K` at *implicit* transparency, so every `rw` below
-- finds its pattern without the global `respectTransparency.types` escape hatch (`cause:
-- upstream`; load-bearing: without the attribute every `rw` below fails to find its pattern).
attribute [local implicit_reducible] moduleCatLeftHomologyData in
/-- **The concrete `Z/B` description of `homologyMap`**, element-wise: transporting the class
`mk z` of a cycle `z ∈ ker S₁.g` back to `S₁.homology` (`moduleCatHomologyIso.inv`), applying
`homologyMap φ` and re-identifying with the explicit presentation of `S₂`
(`moduleCatHomologyIso.hom`) gives the class of `φ.τ₂ z`. -/
lemma moduleCatHomologyIso_hom_homologyMap_mkQ (z : LinearMap.ker S₁.g.hom)
    (hz : φ.τ₂.hom z.val ∈ LinearMap.ker S₂.g.hom) :
    S₂.moduleCatHomologyIso.hom.hom
        ((homologyMap φ).hom (S₁.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨φ.τ₂.hom z.val, hz⟩ : LinearMap.ker S₂.g.hom) := by
  have hcyceq : (cyclesMap φ).hom (S₁.moduleCatCyclesIso.inv.hom z)
      = S₂.moduleCatCyclesIso.inv.hom (⟨φ.τ₂.hom z.val, hz⟩ : LinearMap.ker S₂.g.hom) := by
    apply (ModuleCat.mono_iff_injective S₂.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply,
      moduleCatCyclesIso_inv_iCycles_apply, moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S₁.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S₁.homologyπ.hom (S₁.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, moduleCatCyclesIso_inv_π, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rfl
  have hnat : (homologyMap φ).hom (S₁.homologyπ.hom (S₁.moduleCatCyclesIso.inv.hom z))
      = S₂.homologyπ.hom ((cyclesMap φ).hom (S₁.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  have hDrel : S₂.homologyπ.hom
        (S₂.moduleCatCyclesIso.inv.hom (⟨φ.τ₂.hom z.val, hz⟩ : LinearMap.ker S₂.g.hom))
      = S₂.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨φ.τ₂.hom z.val, hz⟩ : LinearMap.ker S₂.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, moduleCatCyclesIso_inv_π, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

/-- `moduleCatHomologyIso_hom_homologyMap_mkQ` with the classes written through the projection
`moduleCatLeftHomologyData.π` instead of `Submodule.Quotient.mk`. -/
lemma moduleCatHomologyIso_hom_homologyMap_π (z : LinearMap.ker S₁.g.hom)
    (hz : φ.τ₂.hom z.val ∈ LinearMap.ker S₂.g.hom) :
    S₂.moduleCatHomologyIso.hom.hom
        ((homologyMap φ).hom
          (S₁.moduleCatHomologyIso.inv.hom (S₁.moduleCatLeftHomologyData.π.hom z)))
      = S₂.moduleCatLeftHomologyData.π.hom (⟨φ.τ₂.hom z.val, hz⟩ : LinearMap.ker S₂.g.hom) :=
  moduleCatHomologyIso_hom_homologyMap_mkQ φ z hz

end CategoryTheory.ShortComplex
