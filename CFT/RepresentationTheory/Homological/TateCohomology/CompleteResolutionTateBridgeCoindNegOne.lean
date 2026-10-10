/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeNegOne


/-!
# Foundations: degree-`(-1)` module presentation of the coinduced Hom bridge

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

This module supplies the **degree-`(-1)` module presentation** of the coinduced
Hom-complex bridge `tateComplexCoindHomIso`
(`CFT/Foundations/CompleteResolutionTateBridgeCoind.lean`),

  `tateComplex (coind H.subtype B) ≅ Hom_H(P.complex.op, B)`
  where `P = completeStandardResolutionRestricted k H`,

against the concrete modified-homology presentation
`Ĥ₀(G, coind B) = normKer (coind B) / (I_G (coind B) ∩ normKer (coind B))`
(`CFT/ProfiniteCohomology/ModifiedHomologyZero.lean`).

## Route

The coinduced bridge is the **standard** bridge for the module
`coind H.subtype B` over `G`, post-composed with the degreewise `Res ⊣ Coind`
adjunction iso `resCoindYonedaIso B`:

  `tateComplexCoindHomIso B`
    `= tateComplexStandardHomIso (coind H.subtype B)`
    `    ≪≫ ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) _).app _).symm`.

Since the adjunction layer contributes **no** resolution comparison — only the
degreewise `k`-linear iso `resCoindHomEquiv` — the degree-`(-1)` presentation is
obtained by:

* instantiating the *sibling* standard-bridge presentation
  `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`
  (`CFT/Foundations/CompleteResolutionTateBridgeNegOne.lean`) at the group `G`
  and module `coind H.subtype B`; then
* post-composing with the degree-`(-1)` homology map of the adjunction iso
  `(NatIso.mapHomologicalComplex (resCoindYonedaIso B) _).app _`.

## Nodes

* `modifiedHomologyZeroIsoCompleteRestrictedHomNegOne` — the concrete iso
  `Ĥ₀(G, coind B) ≅ (Hom_H(P.complex.op, B)).homology (-1)`.
* `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind` — the degree-`(-1)`
  presentation identity for the coinduced bridge (the deliverable).
  -- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` coind Hom bridge
-/

@[expose] public section

open CategoryTheory Opposite
open ContinuousCohomology

namespace TateCohomology

universe u

-- Route P residual (p15-finite-refactor-1-3/-1-4, operator STANDING generalization):
-- these binders are DELIBERATELY kept [Fintype], NOT migrated to [Finite].
-- Machine-checked cascade (verified -1-4): migrating this file bakes
-- `Fintype.ofFinite` into the exported `modifiedHomologyZero*NegOne` statements,
-- which then breaks downstream ProfiniteCohomology consumers that hold a *bound*
-- [Fintype G] (Type mismatch at TateNegOneShapiroReadOff.lean:481 on
-- `modifiedHomologyZero`, since a bound Fintype is NOT defeq to ofFinite).
-- ProfiniteCohomology is task p15-finite-refactor-6's scope; this residual is the
-- minimal green boundary keeping the cascade inside TateCohomology. Migrate here only
-- after task -6 has migrated the TateNegOne* Shapiro chain.
variable {k G : Type u} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The degreewise `Res ⊣ Coind` adjunction iso of Hom-complexes underlying the
coinduced bridge (the second factor of `tateComplexCoindHomIso`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Res ⊣ Coind Hom-complex iso
noncomputable abbrev coindHomComplexIso {H : Subgroup G} (B : Rep k ↥H) :
    (((linearYoneda k (Rep k G)).obj
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).mapHomologicalComplex
        _).obj ((completeStandardResolution k G).complex.op) ≅
      (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) :=
  ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.up ℤ)).app
    ((completeStandardResolution k G).complex.op)).symm

/-- **Concrete degree-`(-1)` presentation of the coinduced Hom-complex homology.**
The modified homology
`Ĥ₀(G, coind B) = normKer (coind B) / (I_G (coind B) ∩ normKer (coind B))` is
isomorphic to the degree-`(-1)` homology of the restricted Hom-complex
`Hom_H(P.complex.op, B)`.  It is the standard-bridge presentation of the module
`coind H.subtype B` over `G`, post-composed with the degree-`(-1)` homology map
of the `Res ⊣ Coind` adjunction iso `coindHomComplexIso B`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` coind Hom presentation
noncomputable def modifiedHomologyZeroIsoCompleteRestrictedHomNegOne
    {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    modifiedHomologyZero (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≅
      ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op)).homology (-1) :=
  modifiedHomologyZeroIsoCompleteStandardHomNegOne
      (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
      (coindHomComplexIso B)

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`(-1)` module presentation of the coinduced Hom bridge.**  The
degree-`(-1)` outer factor of the coinduced Hom-complex bridge
`tateComplexCoindHomIso B` — namely `(modifiedHomologyZeroIsoTateNegOne
(coind B)).hom` postcomposed with the induced map on degree-`(-1)` homology —
equals the concrete iso `modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B`
from `Ĥ₀(G, coind B)` to the degree-`(-1)` homology of `Hom_H(P.complex.op, B)`.

The proof factors the bridge `tateComplexCoindHomIso B` as the standard bridge at
`coind B` composed with the adjunction iso `coindHomComplexIso B`, splits the
homology `mapIso` (`Functor.mapIso_trans`), and applies the sibling
standard-bridge presentation `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`
instantiated at `G` and `coind B`.  The `up ℤ`-vs-`(down ℤ).symm` shape defeq of
the restricted op complex is confined to the `hsplit` morphism-level equation. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` coind presentation identity
theorem modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind
    {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    (modifiedHomologyZeroIsoTateNegOne (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
            (tateComplexCoindHomIso B)).hom =
      (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B).hom := by
  have key := modifiedHomologyZeroIsoTateNegOne_comp_homologyMap
      (Rep.coind H.subtype B : Rep.{u, u, u} k G)
  -- Split the homology `mapIso` of the factored bridge into the standard-bridge
  -- factor and the adjunction factor `coindHomComplexIso B`.
  have hsplit :
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
          (tateComplexCoindHomIso B)).hom
        = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
              (tateComplexStandardHomIso
                (Rep.coind H.subtype B : Rep.{u, u, u} k G))).hom ≫
          ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
              (coindHomComplexIso B)).hom := by
    rw [tateComplexCoindHomIso, Functor.mapIso_trans, Iso.trans_hom]
    rfl
  rw [hsplit]
  -- Reassociate and apply `key` in term mode (default transparency absorbs the
  -- `up ℤ`-vs-`(down ℤ).symm` shape defeq; the closing `rfl` unfolds the target
  -- iso definition via `Iso.trans_hom`).
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun y => y ≫
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
        (coindHomComplexIso B)).hom) key).trans ?_
  rfl

end TateCohomology
