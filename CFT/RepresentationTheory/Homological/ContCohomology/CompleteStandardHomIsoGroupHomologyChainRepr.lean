/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateNegChainRepr

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomologyIsoGroupHomology


/-!
# Chain- and cycles-level presentation of `completeStandardHomComplexIsoGroupHomology` at `-2`

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:tate-def` (Def. 1.11).

This module delivers item (i) of the machine-checked descent obstruction recorded
in the parent task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-2-1-1-1-1-3-1` (session 37): a
**`homologyπ`-compatible** presentation of the homology-level iso

  `csM := (completeStandardHomComplexIsoGroupHomology M).hom`   (degree `-2`)

so that the parent's element-level `homologyπ` generator descent can push
`HomologicalComplex.homologyπ` outward through `csM`.

## Why a cycles-level compatibility rather than a bare `homologyMap` decomposition

By definition (`CompleteStandardHomologyIsoGroupHomology.lean`)

  `csM = homologyMap (tateComplexStandardHomIso M).inv (-2)
            ≫ (tateCohomologyIsoGroupHomology M (-2) 1 _).hom`.

The first factor is already a `homologyMap`, so `homologyπ` passes it by
`HomologicalComplex.homologyπ_naturality`.  The second factor
`tateCohomologyIsoGroupHomology = (TateCohomology.isoGroupHomology).app`
crosses the `ComplexShape.up ℤ` → group-homology `ChainComplex ℕ` reindexing
(`ConnectData.homologyIsoNeg`), so it is genuinely **not** a `homologyMap` of a
chain map — it cannot be re-presented as one.  What the descent actually needs is
the effect of `homologyπ` composed with it, and that is already available at
degree `Int.negSucc 1 = -2` from the general cycles-level compatibility
`groupCohomology.homologyπ_negTateCyclesIso` (over Mathlib's `restrictionCyclesIso` /
`restrictionLEIso`, exactly parallel to `ConnectData.homologyIsoNeg`).

Composing the two steps gives the deliverable:

  `homologyπ (completeStandardHomComplex M) (-2) ≫ csM`
    `= cyclesMap (tateComplexStandardHomIso M).inv (-2)`
    `    ≫ (negTateCyclesIso M 1).hom ≫ groupHomology.π M 1`,

i.e. `homologyπ` is pushed fully outward to `groupHomology.π`, reducing to a
cycles-level map.  The parent specialises `M := Rep.coind K.subtype C` (Coind-side
object, which the parent's hard constraint explicitly permits to be unfolded).
-/

@[expose] public section

open CategoryTheory

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

-- `Fintype Γ` out of `[Finite Γ]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so the statement below stays
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling of
-- `TateCohomology.CompleteStandardHomologyIsoGroupHomology` (TechDebt.md Part I §21).
noncomputable local instance instFintypeOfFiniteCompleteStandardHomIsoGroupHomologyChainRepr :
    Fintype Γ :=
  Fintype.ofFinite Γ

-- BUMP: A.1 — `homologyFunctor.obj` vs `.homology`, `tateCohomology M (-2)` vs
-- `(tateComplex M).homology (-2)` seams
set_option backward.isDefEq.respectTransparency false in
/-- **`homologyπ`-compatible presentation of `completeStandardHomComplexIsoGroupHomology`
at degree `-2`.**

Pushing `HomologicalComplex.homologyπ` of the complete-standard Hom complex at
degree `-2` through the negative-degree reduction iso
`completeStandardHomComplexIsoGroupHomology M` yields the cycles-level composite

  `cyclesMap (tateComplexStandardHomIso M).inv (-2)`
  `  ≫ (negTateCyclesIso M 1).hom ≫ groupHomology.π M 1`.

The first (`homologyMap`) factor of `csM` is peeled by
`HomologicalComplex.homologyπ_naturality`; the abstract Tate/group-homology factor
`tateCohomologyIsoGroupHomology M (-2) 1` is peeled by the general cycles-level
compatibility `groupCohomology.homologyπ_negTateCyclesIso M 1` at `Int.negSucc 1 = -2`.

This is item (i) of the parent's descent obstruction: it lets the parent rewrite
`csM (homologyπ z)` into `groupHomology.π ((negTateCyclesIso M 1).hom (cyclesMap … z))`,
i.e. push `homologyπ` fully outward through `csM`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:tate-def (Def. 1.11)
theorem homologyπ_completeStandardHomComplexIsoGroupHomology (M : Rep k Γ) :
    (TateCohomology.completeStandardHomComplex M).homologyπ (-2 : ℤ)
        ≫ (TateCohomology.completeStandardHomComplexIsoGroupHomology M).hom
      = HomologicalComplex.cyclesMap (TateCohomology.tateComplexStandardHomIso M).inv (-2 : ℤ)
          ≫ (groupCohomology.negTateCyclesIso M 1).hom ≫ groupHomology.π M 1 := by
  -- `csM` factors as its `homologyMap` leg followed by the abstract
  -- Tate/group-homology iso.
  have hcsM : (TateCohomology.completeStandardHomComplexIsoGroupHomology M).hom
      = HomologicalComplex.homologyMap (TateCohomology.tateComplexStandardHomIso M).inv (-2 : ℤ)
          ≫ (TateCohomology.tateCohomologyIsoGroupHomology M (-2) 1 (by norm_num)).hom := by
    rw [TateCohomology.completeStandardHomComplexIsoGroupHomology]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
      HomologicalComplex.homologyFunctor_map (ModuleCat k) (ComplexShape.up ℤ) (-2 : ℤ)]
  rw [hcsM]
  -- Peel the first (`homologyMap`) factor via `homologyπ` naturality.
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]
  -- Strip the common `cyclesMap` prefix and peel the abstract Tate factor via the
  -- general cycles-level compatibility at `Int.negSucc 1 = -2`.
  congr 1
  exact groupCohomology.homologyπ_negTateCyclesIso M 1

end ContinuousCohomology
