/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): migrating this
-- statement-level file cascades OUT of Foundations into ProfiniteCohomology consumers
-- (TateNegOneShapiroReadOff/Crux via CompleteResolutionTateBridgeCoindNegOne); kept
-- [Fintype] per operator STANDING generalization (commit 2343add70, 2026-07-25):
-- auto-justify measured cross-part defeq breaks, no per-batch gate.
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZero

public import CFT.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Foundations: degree-`0` module presentation of the standard Hom bridge

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module supplies the **degree-`0` short-complex presentation** of the
standard Hom-complex bridge `tateComplexStandardHomIso`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`),

  `tateComplex B ≅ Hom_H(Q.complex.op, B)`  where `Q = completeStandardResolution k H`,

against the concrete degree-`0` Tate presentation
`Ĥ⁰(H, B) = B^H / N_H B`
(`CFT/ProfiniteCohomology/TateCohomologyZero.lean`).

Mirroring the degree-`(-1)` companion `CompleteResolutionTateBridgeNegOne.lean`
(which builds `completeStandardHomScNegOneIso` against `normShortComplex`), the
degree `-1 → 0 → 1` short complex of `completeStandardHomComplex B` is transported
through the chain isomorphism `tateComplexStandardHomIso B` onto the Tate side and
then through `tateComplexScZeroIso B` onto the norm short complex
`normShortComplexZero B` (whose middle homology is `B^H / N_H B`).

The incoming (`-1 → 0`) seam of `completeStandardHomComplex B` is the transposed
complete seam `ε ≫ μ` (`completeStandardComplex.d_zero_negOne`), which evaluates
to the norm `N_H` (`completeSeam_comp_dualXIso_eq_norm`,
`dualHomChainsXIso_symm_hom_seam_single`); the outgoing (`0 → 1`) differential is
the degree-`0` group-cohomology differential `d₀₁` (positive-bridge value from
`inhomogeneousCochainsStandardHomIso_hom_f_zero_single`).  Both facts are already
packaged inside `tateComplexScZeroIso` on the Tate side, so no new short-complex
content is needed beyond the transport, exactly as in the `-1` companion.

## Nodes

* `standardHomScZeroIso` — the degree `-1 → 0 → 1` short complex of
  `completeStandardHomComplex B`, transported through `tateComplexStandardHomIso`
  and `tateComplexScZeroIso`, is isomorphic to `normShortComplexZero B`.
* `standardHom_invariants_eq_ker_d₀₁` / `standardHom_normSubmodule_map_ofEq` — the
  invariants=`ker(d₀₁)` identification and the fact that `N_H B` maps onto the
  boundaries of `standardHomScZeroIso`'s target under it (re-exported from
  `TateCohomologyZero.lean`, since that target is exactly `normShortComplexZero B`).
  -- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` Hom bridge
-/

@[expose] public section

open CategoryTheory
open ContinuousCohomology

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Fintype H] [DecidableEq H]

-- The re-exported degree-`0` identifications below inherit `[Fintype H]`/`[DecidableEq H]`
-- from the section even where the underlying `TateCohomologyZero` lemma is stated more
-- generally; silence the resulting "unused section variable" linter noise.

/-- **Degree-`0` short complex of the standard Hom-complex, on the norm slice.**
The degree `-1 → 0 → 1` short complex of `completeStandardHomComplex B`,
transported through the chain isomorphism `tateComplexStandardHomIso B` onto the
Tate side and then through `tateComplexScZeroIso B`, is isomorphic to the
degree-`0` norm short complex `normShortComplexZero B` (whose middle homology is
`Ĥ⁰(H, B) = B^H / N_H B`).

Concretely this realises the `ShortComplex.isoMk` described by the task: the
middle component is the degree-`0` evaluation iso `standardHomEvalZeroIso B`
(packaged inside `tateComplexStandardXIso`/`tateComplexScZeroIso`), the incoming
`-1 → 0` square pins the transposed complete seam `ε ≫ μ`
(`completeStandardComplex.d_zero_negOne`) to the norm seam `B.norm` of
`normShortComplexZero B`, and the outgoing `0 → 1` square pins the degree-`0`
Hom differential to `d₀₁ B`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` Hom short complex
noncomputable def standardHomScZeroIso (B : Rep k H) :
    (completeStandardHomComplex B).sc' (-1) 0 1 ≅
      ContinuousCohomology.normShortComplexZero B :=
  ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-1) 0 1).mapIso (tateComplexStandardHomIso B)).symm ≪≫
    ContinuousCohomology.tateComplexScZeroIso B
attribute [implicit_reducible] standardHomScZeroIso

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedSectionVars false in
/-- **Invariants = `ker(d₀₁)` for the target of `standardHomScZeroIso`.**  The
target `normShortComplexZero B` of `standardHomScZeroIso` is exactly the Tate
degree-`0` norm short complex, so this is `invariants_eq_ker_d₀₁` re-exported for
the assembly child. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — B^H = ker d₀₁
theorem standardHom_invariants_eq_ker_d₀₁ (B : Rep k H) :
    B.ρ.invariants = LinearMap.ker (groupCohomology.d₀₁ B).hom :=
  ContinuousCohomology.invariants_eq_ker_d₀₁ B

set_option linter.unusedDecidableInType false in
set_option linter.unusedSectionVars false in
/-- **`N_H B` maps onto the boundaries of `standardHomScZeroIso`'s target.**
Under `B^H = ker(d₀₁)` (`standardHom_invariants_eq_ker_d₀₁`) the norm submodule
`N_H B = normSubmodule B` maps to the boundaries
`range((normShortComplexZero B).moduleCatToCycles)`.  Since
`standardHomScZeroIso`'s target is exactly `normShortComplexZero B`, this is
`normSubmodule_map_ofEq` re-exported for the assembly child. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — N_H B = boundaries
theorem standardHom_normSubmodule_map_ofEq (B : Rep k H) :
    (ContinuousCohomology.normSubmodule B).map
        (LinearEquiv.ofEq _ _
          (ContinuousCohomology.invariants_eq_ker_d₀₁ B)).toLinearMap =
      LinearMap.range
        (ContinuousCohomology.normShortComplexZero B).moduleCatToCycles :=
  ContinuousCohomology.normSubmodule_map_ofEq B

/-- **Degree-`0` invariants presentation of the standard Hom-complex.**  The
degree-`0` homology of `completeStandardHomComplex B` is isomorphic to the Tate
degree-`0` presentation `B^H / N_H B`.  This mirrors
`ContinuousCohomology.tateCohomologyZeroIso`, but is built **directly** from
the standard-Hom short-complex identification `standardHomScZeroIso B` (an honest
invariants presentation of the degree-`0` slice of the Hom-complex — not the
circular composite through `tateComplexStandardHomIso`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — H⁰(Hom-complex) ≅ B^H / N_H B
noncomputable def standardHomZeroIso (B : Rep k H) :
    (completeStandardHomComplex B).homology 0 ≅
      ModuleCat.of k (B.ρ.invariants ⧸ ContinuousCohomology.normSubmodule B) :=
  ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (standardHomScZeroIso B) ≪≫
      (ContinuousCohomology.normShortComplexZero B).moduleCatHomologyIso ≪≫
        (Submodule.Quotient.equiv _ _
          (LinearEquiv.ofEq _ _ (standardHom_invariants_eq_ker_d₀₁ B))
          (standardHom_normSubmodule_map_ofEq B)).symm.toModuleIso

/-- **Invariants-level degree-`0` handle for the standard Hom-complex.**  The
canonical surjection `B^H ↠ H⁰(completeStandardHomComplex B)`: the quotient map
`B^H → B^H / N_H B` followed by the presentation iso `standardHomZeroIso`.  This
is the parent deliverable `standardHomZeroπ`, assembled independently in parallel
to `ContinuousCohomology.tateZeroπ`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — B^H ↠ H⁰(Hom-complex)
noncomputable def standardHomZeroπ (B : Rep k H) :
    ModuleCat.of k B.ρ.invariants ⟶ (completeStandardHomComplex B).homology 0 :=
  ModuleCat.ofHom (Submodule.mkQ (ContinuousCohomology.normSubmodule B)) ≫
    (standardHomZeroIso B).inv

/-!
`standardHomScZeroIso` (a `≪≫` of a functor image and a known short-complex iso),
`standardHomZeroIso` (a `≪≫`-relabelling of four presentation isos) and `standardHomZeroπ`
(a composite `mkQ ≫ iso.inv`) are transparent wrappers, the exact mirrors of the tagged
`tateComplexScZeroIso`/`tateCohomologyZeroIso`/`tateZeroπ`; their consumers have to see through
them, so they are tagged `implicit_reducible` (PORT_STANDARD.md §3 rule 2).  The attribute is
applied post hoc so the declaration headers stay byte-identical to `port-source`.
-/
attribute [implicit_reducible] standardHomZeroIso standardHomZeroπ

/-- Compatibility: `standardHomZeroπ` followed by the presentation iso is the
quotient projection `B^H → B^H / N_H B` (mirror of
`tateZeroπ_comp_tateCohomologyZeroIso_hom`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
@[simp]
theorem standardHomZeroπ_comp_standardHomZeroIso_hom (B : Rep k H) :
    standardHomZeroπ B ≫ (standardHomZeroIso B).hom =
      ModuleCat.ofHom (Submodule.mkQ (ContinuousCohomology.normSubmodule B)) := by
  simp [standardHomZeroπ]

/-- The invariants-level degree-`0` handle `standardHomZeroπ` is surjective
(mirror of `tateZeroπ_surjective`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem standardHomZeroπ_surjective (B : Rep k H) :
    Function.Surjective (standardHomZeroπ B) := by
  simp only [standardHomZeroπ, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (standardHomZeroIso B).inv).2.comp
    (Submodule.mkQ_surjective _)

/-- **Degree-`0` bridge compatibility.**  The Tate degree-`0` handle
`tateZeroπ B`, pushed through the degree-`0` homology map of the chain
isomorphism `tateComplexStandardHomIso B`, is exactly the standard-Hom
degree-`0` handle `standardHomZeroπ B`.

Both `tateCohomologyZeroIso` (Tate side) and `standardHomZeroIso` (Hom side)
are assembled through the *same* norm-quotient presentation
`B^H → B^H / N_H B` (the `normShortComplexZero B` factors `R`/`S` below), and
`standardHomScZeroIso B` is `tateComplexScZeroIso B` precomposed with the
degree-`0` short-complex image of `(tateComplexStandardHomIso B).symm`.  The
remaining discrepancy is the naturality square of `homologyIsoSc'` for the
chain map `(tateComplexStandardHomIso B).hom`, supplied by
`HomologicalComplex.homologyMapIso_inv_homologyIsoSc'_inv_homologyMap`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` bridge compatibility
theorem tateZeroπ_comp_homologyMap_tateComplexStandardHomIso (B : Rep k H) :
    ContinuousCohomology.tateZeroπ B ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
          (tateComplexStandardHomIso B).hom
      = standardHomZeroπ B := by
  -- `homologyMap` of the chain iso, transported through `homologyIsoSc'`/`homologyMapIso`.
  have tail := HomologicalComplex.homologyMapIso_inv_homologyIsoSc'_inv_homologyMap (-1) 0 1
    (by simp) (by simp) (tateComplexStandardHomIso B)
    (ContinuousCohomology.tateComplexScZeroIso B)
  rw [← standardHomScZeroIso] at tail
  -- The left side with `tateZeroπ`/`tateCohomologyZeroIso` spelled out on `tateComplex B`'s
  -- homology (their codomain `(tateCohomologyFunctor 0).obj B` is Mathlib's plain `def`, so
  -- the goal cannot be rewritten in place).
  have key :
      (ModuleCat.ofHom (Submodule.mkQ (ContinuousCohomology.normSubmodule B)) ≫
          ((tateComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
            ShortComplex.homologyMapIso (ContinuousCohomology.tateComplexScZeroIso B) ≪≫
              (ContinuousCohomology.normShortComplexZero B).moduleCatHomologyIso ≪≫
                (Submodule.Quotient.equiv _ _
                  (LinearEquiv.ofEq _ _ (ContinuousCohomology.invariants_eq_ker_d₀₁ B))
                  (ContinuousCohomology.normSubmodule_map_ofEq B)).symm.toModuleIso).inv) ≫
          HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom 0 =
        standardHomZeroπ B := by
    simp only [standardHomZeroπ, standardHomZeroIso, Iso.trans_inv, Category.assoc]
    rw [tail]
  exact key

end TateCohomology
