/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro

/-!
# Foundations: the Shapiro `indIso` degree-`n` fold lemma

blueprint.tex `foundations:shapiro` (Prop. 1.13).

This module isolates a single generic, sorry-free rewrite used by the ℤ Hom ↔
tensor-coinvariants intertwiner residual (`CompleteStandardHomIntertwiner`,
child task `p15-degree-one-anchor-1-4-1-4-1`): the three homology factors that
`groupHomology.indIso` unfolds into — `inhomogeneousChainsIso`, the
⊗-coinvariants `coinvariantsTensorResProjectiveResolutionIso.inv`, and the
change-of-resolution `groupHomologyIso …).inv` over the restricted bar
resolution — fold back into the single `(groupHomology.indIso S M n).hom`.

It lives in its **own file** deliberately: the consumer module installs
`attribute [local instance] Fintype.ofFinite`, under which the closing
`exact (Category.assoc _ _ _).symm` (which reconciles the
`barComplex k G` / `(barResolution k G).complex` presentation seam by `isDefEq`)
`whnf`-explodes at 800000 heartbeats on the `Fintype.ofFinite`-driven
coinvariants reduction (ELABORATION.md anti-pattern C).  Proved here in a clean
context — with no such local instance — the same term-mode reconciliation costs
only a fraction of the default budget, and the consumer imports the finished,
already-`isDefEq`-checked lemma (ELABORATION.md technique 1: own the seam once).
-/

@[expose] public section

open CategoryTheory Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [DecidableEq G]

omit [DecidableEq G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Route (A) fold (generic Shapiro `indIso` re-assembly, ELABORATION.md technique 1).**

The three Shapiro `groupHomology.indIso` homology factors —
`inhomogeneousChainsIso`, the ⊗-coinvariants
`coinvariantsTensorResProjectiveResolutionIso.inv`, and the change-of-resolution
`groupHomologyIso …).inv` over the restricted bar resolution — fold back into the
single `(groupHomology.indIso S M 1).hom`.

Proved as a named, reusable rewrite: the `barComplex k G` ↔
`(barResolution k G).complex` presentation seam that a plain `rw [Category.assoc]`
rejects under `instances` transparency (the documented ℤ elaboration wall; child
`…-1-4-1` session 1) is discharged in term mode by `exact (Category.assoc _ _ _).symm`,
which reconciles the two presentations by `isDefEq` rather than by a `rw` motive. -/
theorem indIso_hom_eq_homologyMap_chainsTensor_factors
    (S : Subgroup G) (M : Rep.{u} k S) :
    HomologicalComplex.homologyMap
          (groupHomology.inhomogeneousChainsIso (ind S.subtype M :)).hom 1
        ≫ HomologicalComplex.homologyMap
            (groupHomology.coinvariantsTensorResProjectiveResolutionIso S M
              (barResolution k G)).inv 1
          ≫ (groupHomologyIso M 1
              ((resFunctor.{u} S.subtype).mapProjectiveResolution (barResolution k G))).inv
      = (groupHomology.indIso S M 1).hom := by
  rw [groupHomology.indIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp]
  exact (Category.assoc _ _ _).symm

end TateCohomology
