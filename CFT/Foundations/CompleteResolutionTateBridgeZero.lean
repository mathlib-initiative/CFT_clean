/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): migrating this
-- statement-level file cascades OUT of Foundations into ProfiniteCohomology consumers
-- (TateNegOneShapiroReadOff/Crux via CompleteResolutionTateBridgeCoindNegOne); kept
-- [Fintype] per operator STANDING generalization (commit 2343add70, 2026-07-25):
-- auto-justify measured cross-part defeq breaks, no per-batch gate.
import CFT.Foundations.CompleteResolutionTateBridge
import CFT.ProfiniteCohomology.TateCohomologyZero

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

open CategoryTheory
open CFT.ProfiniteCohomology

namespace CFT.Foundations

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
      CFT.ProfiniteCohomology.normShortComplexZero B :=
  ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-1) 0 1).mapIso (tateComplexStandardHomIso B)).symm ≪≫
    CFT.ProfiniteCohomology.tateComplexScZeroIso B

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
  CFT.ProfiniteCohomology.invariants_eq_ker_d₀₁ B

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
    (CFT.ProfiniteCohomology.normSubmodule B).map
        (LinearEquiv.ofEq _ _
          (CFT.ProfiniteCohomology.invariants_eq_ker_d₀₁ B)).toLinearMap =
      LinearMap.range
        (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatToCycles :=
  CFT.ProfiniteCohomology.normSubmodule_map_ofEq B

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` invariants presentation of the standard Hom-complex.**  The
degree-`0` homology of `completeStandardHomComplex B` is isomorphic to the Tate
degree-`0` presentation `B^H / N_H B`.  This mirrors
`CFT.ProfiniteCohomology.tateCohomologyZeroIso`, but is built **directly** from
the standard-Hom short-complex identification `standardHomScZeroIso B` (an honest
invariants presentation of the degree-`0` slice of the Hom-complex — not the
circular composite through `tateComplexStandardHomIso`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — H⁰(Hom-complex) ≅ B^H / N_H B
noncomputable def standardHomZeroIso (B : Rep k H) :
    (completeStandardHomComplex B).homology 0 ≅
      ModuleCat.of k (B.ρ.invariants ⧸ CFT.ProfiniteCohomology.normSubmodule B) :=
  ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (standardHomScZeroIso B) ≪≫
      (CFT.ProfiniteCohomology.normShortComplexZero B).moduleCatHomologyIso ≪≫
        (Submodule.Quotient.equiv _ _
          (LinearEquiv.ofEq _ _ (standardHom_invariants_eq_ker_d₀₁ B))
          (standardHom_normSubmodule_map_ofEq B)).symm.toModuleIso

/-- **Invariants-level degree-`0` handle for the standard Hom-complex.**  The
canonical surjection `B^H ↠ H⁰(completeStandardHomComplex B)`: the quotient map
`B^H → B^H / N_H B` followed by the presentation iso `standardHomZeroIso`.  This
is the parent deliverable `standardHomZeroπ`, assembled independently in parallel
to `CFT.ProfiniteCohomology.tateZeroπ`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — B^H ↠ H⁰(Hom-complex)
noncomputable def standardHomZeroπ (B : Rep k H) :
    ModuleCat.of k B.ρ.invariants ⟶ (completeStandardHomComplex B).homology 0 :=
  ModuleCat.ofHom (Submodule.mkQ (CFT.ProfiniteCohomology.normSubmodule B)) ≫
    (standardHomZeroIso B).inv

/-- Compatibility: `standardHomZeroπ` followed by the presentation iso is the
quotient projection `B^H → B^H / N_H B` (mirror of
`tateZeroπ_comp_tateCohomologyZeroIso_hom`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
@[simp]
theorem standardHomZeroπ_comp_standardHomZeroIso_hom (B : Rep k H) :
    standardHomZeroπ B ≫ (standardHomZeroIso B).hom =
      ModuleCat.ofHom (Submodule.mkQ (CFT.ProfiniteCohomology.normSubmodule B)) := by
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

set_option backward.isDefEq.respectTransparency false in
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
`HomologicalComplex.homologyFunctorIso'`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` bridge compatibility
theorem tateZeroπ_comp_homologyMap_tateComplexStandardHomIso (B : Rep k H) :
    CFT.ProfiniteCohomology.tateZeroπ B ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
          (tateComplexStandardHomIso B).hom
      = standardHomZeroπ B := by
  -- Naturality square of `homologyIsoSc'` for the chain iso, reduced to the
  -- naturality of `natIsoSc'` under `ShortComplex.homologyMap`.
  have hnat :
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
          (tateComplexStandardHomIso B).hom ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1
            (by simp) (by simp)).hom
      = ((tateComplex B).homologyIsoSc' (-1) 0 1
            (by simp) (by simp)).hom ≫
          ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat k)
                (ComplexShape.up ℤ) (-1) 0 1).map (tateComplexStandardHomIso B).hom) := by
    have h := (HomologicalComplex.natIsoSc' (ModuleCat k) (ComplexShape.up ℤ)
        (-1) 0 1 (by simp) (by simp)).hom.naturality (tateComplexStandardHomIso B).hom
    have h2 := congrArg
      (fun g => (ShortComplex.homologyFunctor (ModuleCat k)).map g) h
    simp only [ShortComplex.homologyFunctor_map,
      ShortComplex.homologyMap_comp] at h2
    simp only [HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap,
      HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom]
    exact h2
  -- The core identity: `homologyMap f ≫ (standardHomZeroIso B).hom`
  -- equals `(tateCohomologyZeroIso B).hom`, since both presentation isos share
  -- the norm-quotient tail and `standardHomScZeroIso` is `tateComplexScZeroIso`
  -- precomposed with the degree-`0` image of `(tateComplexStandardHomIso B).symm`.
  have hkey :
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            (tateComplexStandardHomIso B).hom ≫ (standardHomZeroIso B).hom
        = (CFT.ProfiniteCohomology.tateCohomologyZeroIso B).hom := by
    rw [standardHomZeroIso, CFT.ProfiniteCohomology.tateCohomologyZeroIso]
    have hc :
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat k)
              (ComplexShape.up ℤ) (-1) 0 1).map (tateComplexStandardHomIso B).hom)
          ≫ ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat k)
              (ComplexShape.up ℤ) (-1) 0 1).map (tateComplexStandardHomIso B).inv) = 𝟙 _ := by
      rw [← ShortComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, ShortComplex.homologyMap_id]
    simp only [standardHomScZeroIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
      ShortComplex.homologyMapIso_hom, ShortComplex.homologyMap_comp, Category.assoc]
    erw [reassoc_of% hnat, Category.assoc, reassoc_of% hc]
  -- Rearranged: `homologyMap f = (tateCohomologyZeroIso B).hom ≫ (standardHomZeroIso B).inv`.
  have hmap :
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
          (tateComplexStandardHomIso B).hom
        = (CFT.ProfiniteCohomology.tateCohomologyZeroIso B).hom ≫ (standardHomZeroIso B).inv := by
    exact (Iso.eq_comp_inv _).mpr hkey
  rw [CFT.ProfiniteCohomology.tateZeroπ, standardHomZeroπ, Category.assoc]
  erw [hmap, Iso.inv_hom_id_assoc]

end CFT.Foundations
