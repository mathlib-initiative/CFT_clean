/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AxiomsSubstrate

public import Mathlib.GroupTheory.Index

/-!
# Part 9: Formation modules and class formations (`cf:axioms`)

This module states the class-formation axioms (blueprint `\label{cf:axioms}`) on
top of the open-subgroup-layer substrate from
`CFT/ClassFormations/AxiomsSubstrate.lean`.

A **formation module** for a (profinite) group `G` is a discrete `G`-module `C`
(here a `Rep k G`) together with, for every pair `V ◁ U` of open subgroups (`V`
open and normal in the open subgroup `U`), an isomorphism
`inv_{U/V} : Ĥ²(U/V, C^V) ≃ (1/[U:V]) ℤ/ℤ ⊆ ℚ/ℤ`, subject to two axioms:

* (I)  `Ĥ¹(U/V, C^V) = 0` for every such pair; and
* (II) for every chain `W ⊆ V ⊆ U` of open subgroups normal in `U`, the
  inflation square (`inv_{U/W} ∘ inf = incl ∘ inv_{U/V}`) and the restriction
  square (`inv_{V/W} ∘ res = (·[U:V]) ∘ inv_{U/W}`) commute.

The pair `(G, C)` is then a **class formation** (`IsClassFormation`).

## Main definitions

* `ClassFieldTheory.layerIndex U V` — the index `[U:V]` of the pair `V ≤ U`.
* `ClassFieldTheory.FormationModule A` — the bundled `cf:axioms` structure.
* `ClassFieldTheory.IsClassFormation A` — `(G, C)` is a class formation.

## Main statements

* `ClassFieldTheory.invMap_cor_square` — the corestriction compatibility
  square (`cf:axioms-cor`), stated as a scaffold (`sorry -- proof:
  class-formations-3-2-1`).

## Lean-facing note (`cf:axioms-lean`)

The inflation/restriction/corestriction maps on the finite layers are the
substrate maps `layerInf` / `layerRes` / `layerCor` (built over
`groupCohomology.infNatTrans`, `groupCohomology.map`, and the build node
`foundations:cor`); axiom (II) is two commuting-square fields valued in the
cyclic groups `(1/n)ℤ/ℤ ≅ ℤ/nℤ` (`cyclicTarget n`), with horizontal maps
`cyclicIncl` (inclusion) and `cyclicMul` (multiplication by `[U:V]`). Axiom (I)
is phrased as `IsZero` of the degree-1 layer cohomology. The bundled structure
carries `inv_{U/V}` as a family indexed by pairs of open subgroups with
`V ◁ U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The layer index `[U:V] = #(U/V)` of a pair `V ≤ U` of open subgroups, i.e.
the relative index of `(V : Subgroup G)` in `(U : Subgroup G)`. Equals
`((V.subgroupOf U).index)`; returns `0` if the index is infinite. -/
-- blueprint.tex cf:axioms (the index `[U:V]`)
noncomputable def layerIndex (U V : OpenSubgroup G) : ℕ :=
  (V : Subgroup G).relIndex (U : Subgroup G)

-- Transparent wrapper (`Subgroup.relIndex` of the two underlying subgroups):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerIndex

/-- Multiplicativity of the layer index in a tower `W ⊆ V ⊆ U`:
`[U:W] = [U:V]·[V:W]`. -/
-- blueprint.tex cf:axioms (index multiplicativity underpinning axiom (II))
theorem layerIndex_mul {U V W : OpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    layerIndex U W = layerIndex U V * layerIndex V W := by
  have h := Subgroup.relIndex_mul_relIndex (H := (W : Subgroup G)) (K := (V : Subgroup G))
    (L := (U : Subgroup G)) (fun x hx => hWV hx) (fun x hx => hVU hx)
  simp only [layerIndex]
  rw [mul_comm]
  exact h.symm

/-- In a tower `W ⊆ V ⊆ U`, `[U:V]` divides `[U:W]` (horizontal inclusion of the
inflation square). -/
-- blueprint.tex cf:axioms (inflation-square inclusion `(1/[U:V]) ↪ (1/[U:W])`)
theorem layerIndex_dvd_inf {U V W : OpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    layerIndex U V ∣ layerIndex U W := by
  rw [layerIndex_mul hWV hVU]; exact dvd_mul_right _ _

/-- In a tower `W ⊆ V ⊆ U`, `[V:W]` divides `[U:W]` (horizontal inclusion of the
corestriction square `cf:axioms-cor`). -/
-- blueprint.tex cf:axioms-cor (corestriction-square inclusion `(1/[V:W]) ↪ (1/[U:W])`)
theorem layerIndex_dvd_cor {U V W : OpenSubgroup G} (hWV : W ≤ V) (hVU : V ≤ U) :
    layerIndex V W ∣ layerIndex U W := by
  rw [layerIndex_mul hWV hVU]; exact dvd_mul_left _ _

/-- **A formation module** (`cf:axioms`) for the (profinite) group `G` on the
discrete `G`-module `C = A`: for every pair `V ◁ U` of open subgroups an
invariant isomorphism `inv_{U/V} : Ĥ²(U/V, C^V) ≃ (1/[U:V]) ℤ/ℤ`, together with
axioms (I) and (II).

The `index_ne_zero` field records that each `[U:V]` is finite (nonzero) — this is
the standing profinite hypothesis of `cf:axioms` ("open subgroups of the
profinite group `G`", so all layers `U/V` are finite) that the cyclic targets
`(1/[U:V])ℤ/ℤ` and the horizontal maps `cyclicIncl`/`cyclicMul` of axiom (II)
depend on. -/
-- blueprint.tex cf:axioms (Def.: formation module)
structure FormationModule (A : Rep k G) where
  /-- The invariant isomorphism `inv_{U/V} : Ĥ²(U/V, C^V) ≃ (1/[U:V])ℤ/ℤ` for
  every pair `V ◁ U` of open subgroups (`V` normal in `U`). -/
  inv : ∀ (U V : OpenSubgroup G) (hVU : V ≤ U)
      [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal],
      layerCohH2 A U V hVU ≃+ (cyclicTarget (layerIndex U V))
  /-- Each layer `U/V` is finite: `[U:V] ≠ 0` (the profinite standing hypothesis
  of `cf:axioms`). -/
  index_ne_zero : ∀ (U V : OpenSubgroup G), V ≤ U → layerIndex U V ≠ 0
  /-- **Axiom (I)**: `Ĥ¹(U/V, C^V) = 0` for every pair `V ◁ U`. -/
  h1_trivial : ∀ (U V : OpenSubgroup G) (hVU : V ≤ U)
      [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal],
      IsZero (layerCohH1 A U V hVU)
  /-- **Axiom (II), inflation square**: for a chain `W ⊆ V ⊆ U` of open subgroups
  normal in `U`, `inv_{U/W} ∘ inf = incl ∘ inv_{U/V}`. -/
  inf_square : ∀ (U V W : OpenSubgroup G) (hWV : W ≤ V) (hVU : V ≤ U)
      [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
      [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
      (x : layerCohH2 A U V hVU),
      inv U W (hWV.trans hVU) ((layerInf A U V W hWV hVU).hom x)
        = cyclicIncl (layerIndex_dvd_inf hWV hVU)
            (index_ne_zero U W (hWV.trans hVU)) (inv U V hVU x)
  /-- **Axiom (II), restriction square**: for a chain `W ⊆ V ⊆ U` of open
  subgroups normal in `U`, `inv_{V/W} ∘ res = (·[U:V]) ∘ inv_{U/W}`. The element
  cast `layerIndex_mul ▸ …` transports along `[U:W] = [U:V]·[V:W]` so that
  `cyclicMul [U:V] [V:W]` (multiplication by `[U:V]`) applies. -/
  res_square : ∀ (U V W : OpenSubgroup G) (hWV : W ≤ V) (hVU : V ≤ U)
      [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
      [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
      [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal]
      (x : layerCohH2 A U W (hWV.trans hVU)),
      inv V W hWV ((layerRes A U V W hWV hVU).hom x)
        = cyclicMul (layerIndex U V) (layerIndex V W)
            (index_ne_zero U V hVU) (index_ne_zero V W hWV)
            (layerIndex_mul hWV hVU ▸ inv U W (hWV.trans hVU) x)

/-- **A class formation** (`cf:axioms`): the pair `(G, C)` where `C = A` carries a
formation-module structure. -/
-- blueprint.tex cf:axioms ("The pair (G,C) is then called a class formation")
def IsClassFormation (A : Rep k G) : Prop := Nonempty (FormationModule A)

/-- **Corestriction compatibility** (`cf:axioms-cor`): combining axiom (II) with
`cor ∘ res = [U:V]` (`foundations:cor-res`) yields the dual square for
corestriction, `inv_{U/W} ∘ cor = incl ∘ inv_{V/W}`, for a chain `W ⊆ V ⊆ U` of
open subgroups normal in `U` (with `U/W ⧸ (V/W)` finite so that `layerCor`
exists). -/
-- blueprint.tex cf:axioms-cor (Remark: corestriction square)
theorem invMap_cor_square (A : Rep k G) (fm : FormationModule A)
    (U V W : OpenSubgroup G) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal]
    [Finite ((↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) ⧸
      (layerResHom U V W hVU).range)]
    (x : layerCohH2 A V W hWV) :
    fm.inv U W (hWV.trans hVU) ((layerCor A U V W hWV hVU).hom x)
      = cyclicIncl (layerIndex_dvd_cor hWV hVU)
          (fm.index_ne_zero U W (hWV.trans hVU)) (fm.inv V W hWV x) := by
  -- Abbreviations for the two layer indices `a = [U:V]`, `q = [V:W]` (so `[U:W] = a*q`).
  set a := layerIndex U V with ha_def
  set q := layerIndex V W with hq_def
  have hane : a ≠ 0 := fm.index_ne_zero U V hVU
  have hqne : q ≠ 0 := fm.index_ne_zero V W hWV
  -- **Step 1: `layerRes` is surjective on Ĥ².** Via axiom (II) restriction square,
  -- `inv_{V/W} ∘ res = cyclicMul a q ∘ (cast) ∘ inv_{U/W}`, and `cyclicMul a q` is
  -- surjective (`cyclicMul_surjective`), while the `inv`'s and the cast are
  -- bijections; so `res` is surjective.
  have hsurj : Function.Surjective
      (fun y => (layerRes A U V W hWV hVU).hom y) := by
    intro x'
    obtain ⟨t, ht⟩ := cyclicMul_surjective a q hane hqne (fm.inv V W hWV x')
    refine ⟨(fm.inv U W (hWV.trans hVU)).symm
        ((layerIndex_mul hWV hVU).symm ▸ t), ?_⟩
    apply (fm.inv V W hWV).injective
    rw [fm.res_square U V W hWV hVU, AddEquiv.apply_symm_apply,
      cyclicTarget_cast_cast]
    exact ht
  -- Pick `y` with `res y = x`.
  obtain ⟨y, rfl⟩ := hsurj x
  -- **Step 2: `cor ∘ res = a • id`** (`layerCor_comp_layerRes`) at the element level.
  have hcr : (layerCor A U V W hWV hVU).hom ((layerRes A U V W hWV hVU).hom y)
      = a • y := by
    have h := layerCor_comp_layerRes A U V W hWV hVU
    rw [show (V : Subgroup G).relIndex (U : Subgroup G) = a from rfl] at h
    have h2 := congrArg (fun m : layerCohH2 A U W (hWV.trans hVU) ⟶ _ => m.hom y) h
    simpa using h2
  rw [hcr, map_nsmul, fm.res_square U V W hWV hVU]
  -- **Step 3: reduce to a `ℚ/ℤ`-level identity** on `t := inv_{U/W} y`.
  set t := fm.inv U W (hWV.trans hVU) y with ht_def
  apply Subtype.ext
  simp only [cyclicIncl, AddSubgroup.coe_inclusion, coe_cyclicMul, coe_cyclicTarget_cast,
    AddSubmonoidClass.coe_nsmul]
  rw [ha_def]

end ClassFieldTheory
