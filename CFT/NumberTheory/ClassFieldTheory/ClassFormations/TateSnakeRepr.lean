/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeLayerCompact

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import Mathlib.Algebra.Homology.HomologySequence


/-!
# Representative-level snake formula for the Tate connecting map `TateCohomology.δ`

This module packages Mathlib's snake formula on representatives
`HomologicalComplex.HomologySequence.δ_eq`
(`.lake/packages/mathlib/Mathlib/Algebra/Homology/HomologySequence.lean`) into a
concrete cocycle-representative description of the finite-layer Tate connecting
map `TateCohomology.δ hS i` on the explicit `Zⁱ/Bⁱ` cocycle-class models
(`ShortComplex.moduleCatHomologyIso`) used by
`ClassFieldTheory.scHomologyEquiv` / `scLayerTopology`
(`CFT/ClassFormations/WholeLayerCompact.lean`).

`TateCohomology.δ hS i` is the connecting map of the homology long exact sequence of the
short exact sequence of cochain complexes `S.map (tateComplexFunctor k G)`; by
`TateCohomology.δ` it is `(map_tateComplexFunctor_shortExact hS).δ i (i+1) rfl`.
Because `tateCohomology A n = (tateComplex A).homology n = ((tateComplex A).sc n).homology`
(all definitional), the concrete `Zⁱ/Bⁱ` homology-model add-equivalence
`scHomologyEquiv ((tateComplexFunctor k G).obj A).sc n` applies verbatim to the
source `tateCohomology S.X₃ i` and target `tateCohomology S.X₁ (i+1)` of `TateCohomology.δ`.

## Main statement

`tateδ_scHomologyEquiv_symm_mk`: given the snake zig-zag data at degree `i` —
a cocycle `z ∈ ker (Kᵢ³.sc i).g` on `S.X₃`, a lift `x₂` on `S.X₂` with
`g x₂ = z`, and a pull-back `x₁` on `S.X₁` with `f x₁ = d x₂` (which is a cocycle
of `S.X₁` in degree `i+1`, supplied as `hx₁cyc`) — the value of `TateCohomology.δ hS i` on
the concrete class `(scHomologyEquiv …).symm (mk z)` is the concrete class
`(scHomologyEquiv …).symm (mk ⟨x₁, hx₁cyc⟩)`.

This is the representative-level bridge consumed by
`class-formations-6-5-5-5-3-4-3-1-1-3` (assembly), which descends the
representative map through the quotient topology to prove `Continuous (TateCohomology.δ hS i)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

open TateCohomology

universe u

/-- `Fintype` from `Finite`, local to this module: Mathlib's `tateComplexFunctor` needs an
enumeration of the finite group the statement carries as `[Finite G]`. -/
noncomputable local instance instFintypeOfFiniteTateSnakeRepr (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Representative-level snake formula for `TateCohomology.δ`**
(blueprint.tex `cf:tate-les-lc`(i), blueprint.tex ~7250–7356).

Packaging of `HomologicalComplex.HomologySequence.δ_eq` for the Tate complex short
exact sequence `S.map (tateComplexFunctor k G)`, transported to the explicit
`Zⁱ/Bⁱ` cocycle-class models `scHomologyEquiv` (`ShortComplex.moduleCatHomologyIso`)
on the source `tateCohomology S.X₃ i` and target `tateCohomology S.X₁ (i+1)`.

Given the snake zig-zag data at degree `i`:
* a cocycle `z ∈ ker (Kᵢ³.sc i).g` of the degree-`i` term of `tateComplex S.X₃`;
* a lift `x₂` on `tateComplex S.X₂` with `S.g x₂ = z`;
* a pull-back `x₁` on `tateComplex S.X₁` (degree `i+1`) with `S.f x₁ = d x₂`, whose
  cocycle property is supplied as `hx₁cyc`;

the connecting map `TateCohomology.δ hS i` sends the concrete class of `z` to the concrete
class of `x₁`. -/
-- blueprint.tex cf:tate-les-lc (i) — snake formula on representatives, via
-- HomologicalComplex.HomologySequence.δ_eq.
theorem tateδ_scHomologyEquiv_symm_mk
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (i : ℤ)
    (z : LinearMap.ker (((tateComplexFunctor k G).obj S.X₃).sc i).g.hom)
    (x₂ : ((tateComplexFunctor k G).obj S.X₂).X i)
    (hx₂ : ((S.map (tateComplexFunctor k G)).g.f i).hom x₂ = z.val)
    (x₁ : ((tateComplexFunctor k G).obj S.X₁).X (i + 1))
    (hx₁ : ((S.map (tateComplexFunctor k G)).f.f (i + 1)).hom x₁
        = (((tateComplexFunctor k G).obj S.X₂).d i (i + 1)).hom x₂)
    (hx₁cyc : x₁ ∈ LinearMap.ker (((tateComplexFunctor k G).obj S.X₁).sc (i + 1)).g.hom) :
    (TateCohomology.δ hS i).hom
        ((scHomologyEquiv (((tateComplexFunctor k G).obj S.X₃).sc i)).symm
          (Submodule.Quotient.mk z))
      = (scHomologyEquiv (((tateComplexFunctor k G).obj S.X₁).sc (i + 1))).symm
          (Submodule.Quotient.mk (⟨x₁, hx₁cyc⟩ :
            LinearMap.ker (((tateComplexFunctor k G).obj S.X₁).sc (i + 1)).g.hom)) := by
  -- Length (~80 lines). Necessary: Mathlib's `HomologySequence.δ_eq` is stated for morphisms
  -- out of a test object, so every element (`z`, `x₂`, `x₁`) is turned into a morphism out of
  -- `ModuleCat.of k k` and back, and both ends are moved between `homologyπ ∘ liftCycles` and
  -- the `Zⁱ/Bⁱ` model `scHomologyEquiv`. The general lemma behind it is an element-level
  -- `δ_eq` for complexes of modules (Mathlib has none; a Part IV candidate); `hc3`/`hc1` are
  -- its two halves, kept inline because each is 4 lines and needs this declaration's flag.
  -- Not circular: only Mathlib's snake lemma and the cycles/homology isos are used.
  classical
  set M : ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
    S.map (tateComplexFunctor k G) with hM
  have hS' : M.ShortExact := TateCohomology.map_tateComplexFunctor_shortExact hS
  -- Restate the goal in the `M.Xⱼ` forms (definitionally equal to `(tcf).obj S.Xⱼ`).
  change (TateCohomology.δ hS i).hom
        ((scHomologyEquiv (M.X₃.sc i)).symm (Submodule.Quotient.mk z))
      = (scHomologyEquiv (M.X₁.sc (i + 1))).symm
          (Submodule.Quotient.mk
            (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom))
  -- Index computations for `ComplexShape.up ℤ`.
  have hsrcnext : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' (rfl : (ComplexShape.up ℤ).Rel i (i + 1))
  have hnext2 : (ComplexShape.up ℤ).next (i + 1) = i + 2 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (i + 1) (i + 2) (by ring))
  -- Mono of the degree-`(i+2)` component of the injection, from degreewise short exactness.
  have hmono2 : Mono (M.f.f (i + 2)) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact (S := M)).1 hS' (i + 2)).mono_f
  -- The `ModuleCat k`-element realized as a morphism out of `ModuleCat.of k k`.
  let elt : ∀ {N : ModuleCat k}, N → (ModuleCat.of k k ⟶ N) :=
    fun {N} v => ModuleCat.ofHom (LinearMap.toSpanSingleton k N v)
  have elt_apply : ∀ {N : ModuleCat k} (v : N), (elt v).hom (1 : k) = v :=
    fun {N} v => LinearMap.toSpanSingleton_apply_one k N v
  -- Source cocycle fact.
  have hz0 : (M.X₃.d i (i + 1)).hom z.val = 0 := by
    have hzp := z.property
    rw [LinearMap.mem_ker] at hzp
    rw [← hsrcnext]
    exact hzp
  -- `x₃ = elt z.val` is a cocycle: `x₃ ≫ d = 0`.
  have hx₃ : elt z.val ≫ M.X₃.d i (i + 1) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change (M.X₃.d i (i + 1)).hom ((elt z.val).hom 1) = 0
    rw [elt_apply, hz0]
  -- The snake data as morphisms out of `ModuleCat.of k k`.
  have hgf : (elt x₂ ≫ M.g.f i) = elt z.val := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change (M.g.f i).hom ((elt x₂).hom 1) = (elt z.val).hom 1
    rw [elt_apply, elt_apply]; exact hx₂
  have hff : (elt x₁ ≫ ((tateComplexFunctor k G).map S.f).f (i + 1))
      = elt x₂ ≫ ((tateComplexFunctor k G).obj S.X₂).d i (i + 1) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change (((tateComplexFunctor k G).map S.f).f (i + 1)).hom ((elt x₁).hom 1)
      = (((tateComplexFunctor k G).obj S.X₂).d i (i + 1)).hom ((elt x₂).hom 1)
    rw [elt_apply, elt_apply]; exact hx₁
  -- Mathlib's snake formula on representatives.
  have hδ := hS'.δ_eq i (i + 1) rfl (elt z.val) hx₃ (elt x₂) hgf (elt x₁) hff (i + 2) hnext2
  have hδ1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hδ) (1 : k)
  -- `x₁` is a cocycle of `S.X₁` in degree `i+1` (matching δ_eq's internal proof).
  have hcocyc : elt x₁ ≫ ((tateComplexFunctor k G).obj S.X₁).d (i + 1) (i + 2) = 0 := by
    have : Mono (((tateComplexFunctor k G).map S.f).f (i + 2)) := hmono2
    rw [← cancel_mono (((tateComplexFunctor k G).map S.f).f (i + 2)), Category.assoc,
      ← ((tateComplexFunctor k G).map S.f).comm (i + 1) (i + 2),
      reassoc_of% hff, HomologicalComplex.d_comp_d, comp_zero, zero_comp]
  -- Identify the source cycle representative with `moduleCatCyclesIso.inv z`.
  have hc3 : (M.X₃.liftCycles (elt z.val) (i + 1) hsrcnext hx₃).hom (1 : k)
      = ((M.X₃.sc i).moduleCatCyclesIso).inv.hom z := by
    apply (ModuleCat.mono_iff_injective (M.X₃.iCycles i)).1 inferInstance
    rw [← ModuleCat.comp_apply, M.X₃.liftCycles_i, elt_apply]
    exact ((M.X₃.sc i).moduleCatCyclesIso_inv_iCycles_apply z).symm
  -- Identify the target cycle representative with `moduleCatCyclesIso.inv ⟨x₁,_⟩`.
  have hc1 : (M.X₁.liftCycles (elt x₁) (i + 2) hnext2 hcocyc).hom (1 : k)
      = ((M.X₁.sc (i + 1)).moduleCatCyclesIso).inv.hom
          (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom) := by
    apply (ModuleCat.mono_iff_injective (M.X₁.iCycles (i + 1))).1 inferInstance
    rw [← ModuleCat.comp_apply, M.X₁.liftCycles_i, elt_apply]
    exact ((M.X₁.sc (i + 1)).moduleCatCyclesIso_inv_iCycles_apply
      (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom)).symm
  -- Bridge `homologyπ ∘ moduleCatCyclesIso.inv = moduleCatHomologyIso.inv ∘ mk`.
  have hbridge3 : (scHomologyEquiv (M.X₃.sc i)).symm (Submodule.Quotient.mk z)
      = (M.X₃.homologyπ i).hom (((M.X₃.sc i).moduleCatCyclesIso).inv.hom z) :=
    ((M.X₃.sc i).moduleCatCyclesIso_inv_π_apply z).symm
  have hbridge1 : (scHomologyEquiv (M.X₁.sc (i + 1))).symm
        (Submodule.Quotient.mk (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom))
      = (M.X₁.homologyπ (i + 1)).hom
          (((M.X₁.sc (i + 1)).moduleCatCyclesIso).inv.hom
            (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom)) :=
    ((M.X₁.sc (i + 1)).moduleCatCyclesIso_inv_π_apply
      (⟨x₁, hx₁cyc⟩ : LinearMap.ker ((M.X₁.sc (i + 1)).g).hom)).symm
  -- Assemble (`TateCohomology.δ hS i` is the abbreviation of the snake `δ`).
  rw [hbridge3, hbridge1, ← hc3, ← hc1]
  exact hδ1

end ClassFieldTheory
