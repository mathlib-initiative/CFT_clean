/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDuality

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityFunctor

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Part 7: chain-level identifications for the cohomology–homology duality

This module carries chain-level identifications used in the last steps of the
proof of `blueprint.tex \label{profinite-cohom:homology-duality}`.

## Contents

* `ContinuousCohomology.coinvariantsTensoredStandardChainsIso` — a
  chain-complex isomorphism
  `((coinvariantsFunctor ℤ G).mapHC).obj (tensoredStandardComplex A)
     ≅ groupHomology.inhomogeneousChains A` (coinvariants of `P•⊗A` = the
  inhomogeneous chains computing group homology).
* `ContinuousCohomology.fixedPointsDualCoinvIso` — the cochain-complex
  isomorphism
  `(dualStandardResolution A).fixedPoints ≅ charModuleFunctor.mapHC (coinv .op)`,
  assembling the termwise `invariantsCharDualIso` (`profinite-cohom-1-5-3-1-2`)
  with its naturality via `HomologicalComplex.Hom.isoOfComponents`.

## Construction / Reuse

For `coinvariantsTensoredStandardChainsIso` we reuse the full Mathlib pipeline:
`groupHomology.inhomogeneousChainsIso A`, `Rep.barComplex.isoStandardComplex`,
and the monoidal braiding `tensorLeftIsoTensorRight A`.

For `fixedPointsDualCoinvIso` we reuse `invariantsCharDualIso`
(`HomologyDuality.lean`), `charModuleFunctor` (`HomologyDualityFunctor.lean`),
`Rep.coinvariantsFunctor`/`Rep.invariantsFunctor` (Mathlib),
`Functor.mapHomologicalComplex`, `HomologicalComplex.op`, and
`HomologicalComplex.Hom.isoOfComponents` (Mathlib `Algebra.Homology`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace ContinuousCohomology

-- `groupHomology`/`groupCohomology` require the coefficient ring `ℤ : Type 0`
-- and the group `G` to live in the same universe, so we fix `G : Type`.
variable {G : Type} [Group G]

/-- **Coinvariants of the tensored standard resolution are the inhomogeneous
chains.** For a `ℤ`-linear `G`-representation `A`, the complex obtained by taking
`G`-coinvariants termwise of the tensored standard resolution
`tensoredStandardComplex A = P• ⊗ A` is isomorphic, as a chain complex, to the
inhomogeneous chains `groupHomology.inhomogeneousChains A` computing group
homology.

This is the last step of the proof of
`blueprint.tex \label{profinite-cohom:homology-duality}`. -/
-- blueprint.tex profinite-cohom:homology-duality (coinvariants of `P•⊗A` = chains)
noncomputable def coinvariantsTensoredStandardChainsIso (A : Rep ℤ G) [DecidableEq G] :
    ((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (tensoredStandardComplex A)
      ≅ groupHomology.inhomogeneousChains A :=
  -- `inhomogeneousChains A ≅ (barComplex ℤ G).coinvariantsTensorObj A`
  --   `= ((coinvariantsTensor ℤ G).obj A).mapHC.obj (barComplex ℤ G)`
  let e₁ := groupHomology.inhomogeneousChainsIso A
  -- swap the bar resolution for the standard resolution
  let e₂ :=
    (((Rep.coinvariantsTensor ℤ G).obj A).mapHomologicalComplex
        (ComplexShape.down ℕ)).mapIso (Rep.barComplex.isoStandardComplex ℤ G)
  -- braiding: `(coinvariantsTensor ℤ G).obj A = tensorLeft A ⋙ coinvariantsFunctor`
  -- and `tensorLeft A ≅ tensorRight A` gives the switch to right-tensoring
  let e₃ :=
    (NatIso.mapHomologicalComplex
        (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight A)
          (Rep.coinvariantsFunctor ℤ G))
        (ComplexShape.down ℕ)).app (Rep.standardComplex ℤ G)
  (e₃.symm ≪≫ e₂.symm ≪≫ e₁.symm : _)

/-- The coinvariant complex of the tensored standard resolution,
`n ↦ (Pₙ ⊗ A)_G`, obtained by applying the (additive) coinvariants functor
`Rep.coinvariantsFunctor ℤ G` termwise to `tensoredStandardComplex A`. This is the
chain complex whose homology is `groupHomology A` (see
`profinite-cohom-1-5-3-1-4-1-1`). -/
-- blueprint.tex profinite-cohom:homology-duality (the coinvariant complex `(P•⊗A)_G`)
noncomputable def coinvariantsTensoredComplex (A : Rep ℤ G) :
    ChainComplex (ModuleCat ℤ) ℕ :=
  ((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (tensoredStandardComplex A)

@[simp] theorem coinvariantsTensoredComplex_X (A : Rep ℤ G) (n : ℕ) :
    (coinvariantsTensoredComplex A).X n
      = (Rep.coinvariantsFunctor ℤ G).obj ((tensoredStandardComplex A).X n) := rfl

/-- The termwise character-module dual of the coinvariant complex `(P•⊗A)_G`,
`n ↦ CharacterModule ((Pₙ ⊗ A)_G)`, obtained by applying the contravariant
`charModuleFunctor = Hom(-, ℚ/ℤ)` to the opposite of `coinvariantsTensoredComplex`.
This is the target of the cohomology–homology duality's character-module side. -/
-- blueprint.tex profinite-cohom:homology-duality (char.-module dual of `(P•⊗A)_G`)
noncomputable def dualCoinvariantsTensoredComplex (A : Rep ℤ G) :
    CochainComplex (ModuleCat ℤ) ℕ :=
  (charModuleFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (coinvariantsTensoredComplex A).op

@[simp] theorem dualCoinvariantsTensoredComplex_X (A : Rep ℤ G) (n : ℕ) :
    (dualCoinvariantsTensoredComplex A).X n
      = ModuleCat.of ℤ
          (CharacterModule ((Rep.coinvariantsFunctor ℤ G).obj
            ((tensoredStandardComplex A).X n) : Type)) := rfl

/-- **Termwise duality iso for the tensored standard resolution.** The `n`-th
component of the fixed-point complex of `dualStandardResolution A`,
`(invariantsFunctor).obj (charDual (Pₙ ⊗ A))`, is the invariants of the character
dual of `(Pₙ ⊗ A)`, so `invariantsCharDualIso` identifies it with
`CharacterModule ((Pₙ ⊗ A)_G)` — the `n`-th term of
`dualCoinvariantsTensoredComplex A`. This is the termwise input to
`fixedPointsDualCoinvIso`. -/
-- blueprint.tex profinite-cohom:homology-duality (termwise adjunction, per degree)
noncomputable def fixedPointsDualCoinvIsoApp [Finite G] (A : Rep ℤ G) (n : ℕ) :
    ((dualStandardResolution A).fixedPoints).X n
      ≅ (dualCoinvariantsTensoredComplex A).X n :=
  invariantsCharDualIso ((tensoredStandardComplex A).X n)

/-- **Naturality of the termwise duality iso `invariantsCharDualIso`.** For a
morphism `g : A ⟶ B` of `G`-representations, the termwise adjunction
`invariantsCharDualIso` intertwines `(invariantsFunctor).map (charDual g)` (the
dual, contravariant, side) with `charModuleFunctor.map (coinv g).op` (the
character dual of the covariant coinvariants map). This is the naturality
content packaging the (already proven, per degree) `invariantsCharDualIso`; it
is exactly the differential-commutativity square used to assemble
`fixedPointsDualCoinvIso`. -/
-- blueprint.tex profinite-cohom:homology-duality (naturality of the termwise adjunction)
theorem invariantsCharDualIso_naturality {A B : Rep ℤ G} (g : A ⟶ B) :
    (invariantsCharDualIso B).hom
        ≫ charModuleFunctor.map ((Rep.coinvariantsFunctor ℤ G).map g).op
      = (Rep.invariantsFunctor ℤ G).map ((charDualFunctor G).map g.op)
          ≫ (invariantsCharDualIso A).hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  refine DFunLike.ext (F := CharacterModule ((Rep.coinvariantsFunctor ℤ G).obj A : Type))
    _ _ (fun y => ?_)
  induction y using Representation.Coinvariants.induction_on with
  | h a => rfl

/-- **fixedPoints of `dualStandardResolution` ≅ char-module dual of the coinvariant
complex** (`blueprint.tex \label{profinite-cohom:homology-duality}`, the last steps
of the proof). The cochain complex of `G`-invariants of the dualized tensored
standard resolution is isomorphic to the character-module dual of the coinvariant
complex `(P•⊗A)_G`, assembled from the termwise adjunction
`invariantsCharDualIso` (`profinite-cohom-1-5-3-1-2`) via
`HomologicalComplex.Hom.isoOfComponents`.

The differential-commutativity squares (naturality of `invariantsCharDualIso`
with respect to the resolution's differentials) are the naturality content of
the adjunction; their proof is deferred to `profinite-cohom-1-5-3-1-4-1-2-1`. -/
-- blueprint.tex profinite-cohom:homology-duality (fixedPoints ≅ char-module dual of coinv.)
noncomputable def fixedPointsDualCoinvIso [Finite G] [DecidableEq G] (A : Rep ℤ G) :
    (dualStandardResolution A).fixedPoints ≅ dualCoinvariantsTensoredComplex A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => fixedPointsDualCoinvIsoApp A n)
    (fun i j _ => by
      -- Naturality of `invariantsCharDualIso` w.r.t. the differentials: the
      -- termwise adjunction intertwines `(invariantsFunctor).map (charDual d)`
      -- with `charModuleFunctor.map (coinv d).op`. The differentials of both
      -- complexes are, definitionally, the two sides of
      -- `invariantsCharDualIso_naturality` applied to the chain differential
      -- `d j i : Pⱼ⊗A ⟶ Pᵢ⊗A`.
      exact invariantsCharDualIso_naturality ((tensoredStandardComplex A).d j i))

/-- **fixedPoints of `dualStandardResolution` ≅ char-module dual of the
inhomogeneous chains** (`blueprint.tex \label{profinite-cohom:homology-duality}`,
the last steps of the proof). This is the genuine composition of
`fixedPointsDualCoinvIso A`
(`fixedPoints ≅ charModuleFunctor.mapHC (coinvComplex).op`) with the char-module
dual of the chain-complex identification `coinvariantsTensoredStandardChainsIso A`
(`(P•⊗A)_G ≅ groupHomology.inhomogeneousChains A`), transported through
`HomologicalComplex.opFunctor` (to turn a chain iso into an iso of opposite
complexes) and `(charModuleFunctor.mapHomologicalComplex _).mapIso`.

This is the named declaration the parent assembly `profinite-cohom-1-5-3-1-4`
consumes via `HomologicalComplex.homologyMapIso ... i`. No new `sorry`. -/
-- blueprint.tex profinite-cohom:homology-duality (fixedPoints ≅ char-module dual of chains)
noncomputable def fixedPointsDualChainsIso [Finite G] [DecidableEq G] (A : Rep ℤ G) :
    (dualStandardResolution A).fixedPoints ≅
      (charModuleFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (groupHomology.inhomogeneousChains A).op :=
  fixedPointsDualCoinvIso A ≪≫
    (charModuleFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).mapIso
      ((HomologicalComplex.opFunctor (ModuleCat ℤ) (ComplexShape.down ℕ)).mapIso
        (coinvariantsTensoredStandardChainsIso A).symm.op)

/-- **Cohomology–homology duality** (`profinite-cohom:homology-duality`): for a
finite group `G` and a `G`-module `A`, the group cohomology of the algebraic
dual `A* = Hom(A, ℚ/ℤ)` (`charDual A`) in degree `i` is naturally isomorphic to
the character-module dual `(Hᵢ(G, A))* = CharacterModule (Hᵢ(G, A))` of group
homology, for all `i ≥ 0`.

The proof strings together the four steps of the blueprint proof of
`profinite-cohom:homology-duality`:

  Hⁱ(G, A*)
    ≅ Hⁱ((dualStandardResolution A)ᴳ)          -- `acyclicResolutionCohomologyIso`
    ≅ Hⁱ(((P•⊗A)_G)*)                           -- `fixedPointsDualChainsIso`
    ≅ (Hᵢ((P•⊗A)_G))* = (Hᵢ(G, A))*             -- `groupHomologyDualIso`

via `HomologicalComplex.homologyMapIso` applied to the cochain-complex iso
`fixedPointsDualChainsIso A`. (`[DecidableEq G]` is supplied classically only to
build that complex iso; the objects on either side of the composite do not depend
on the chosen instance, since `groupHomology.inhomogeneousChains` carries none.)

This is the assembled deliverable named `cohomologyHomologyDuality`
(`profinite-cohom-1-5-3-1-4`); see the pointer comment in `HomologyDuality.lean`.

Faithful to the blueprint statement `Hⁱ(G, A*) ≅ (Hᵢ(G, A))*`, `i ≥ 0`, with `A*`
the contragredient dual `charDual A` and the right-hand dual taken with respect
to `ℚ/ℤ` (`CharacterModule`). -/
-- blueprint.tex profinite-cohom:homology-duality
noncomputable def cohomologyHomologyDuality [Finite G] (A : Rep ℤ G) (i : ℕ) :
    groupCohomology (charDual A) i ≅
      ModuleCat.of ℤ (CharacterModule (groupHomology A i : Type)) :=
  letI := Classical.decEq G
  TateCohomology.acyclicResolutionCohomologyIso (dualStandardResolution A) i ≪≫
    HomologicalComplex.homologyMapIso (fixedPointsDualChainsIso A) i ≪≫
    groupHomologyDualIso A i

end ContinuousCohomology
