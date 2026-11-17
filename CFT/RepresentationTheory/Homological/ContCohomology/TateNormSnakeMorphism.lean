/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake


/-!
# The `(-1,0)` Tate → norm-complex snake-input morphism: middle columns

This module builds the two *middle* column morphisms of the `(-1,0)` snake-input
morphism `φ` from the Tate snake input at the `(-1,0)` window to the norm-complex
snake input `ContinuousCohomology.normSnakeInput hT`:

* `tateNormSnakeHomF₁ : (tateNegOneZeroSnake hT).L₁ ⟶ (normSnakeInput hT).L₁`,
  the `L₁ = opcycles (-1)` column, whose components are the bridge isos
  `tateOpcyclesIsoNegOne : opcycles(-1) ≅ A_G` (coinvariants) and whose
  naturality squares are `tateOpcyclesIsoNegOne_naturality`;
* `tateNormSnakeHomF₂ : (tateNegOneZeroSnake hT).L₂ ⟶ (normSnakeInput hT).L₂`,
  the `L₂ = cycles 0` column, whose components are the bridge isos
  `tateCyclesIsoZero : cycles(0) ≅ Aᴳ` (invariants) and whose naturality squares
  are `tateCyclesIsoZero_naturality`.

These are the `(-1,0)`-window analogues of `tateSnakeInputHomL₁` /
`snakeInputHomF2` in `CFT/Foundations/Tate.lean`, landing in `normSnakeInput hT`
rather than in the Tate snake input.  The per-object bridge isos and their
horizontal naturality live in `CFT/Foundations/Tate.lean`
(`tateOpcyclesIsoNegOne`, `tateCyclesIsoZero`, and their `_naturality` lemmas).

The seam square `comm₁₂` of the full assembly (`f₁ → f₂`) is the already-built
`TateCohomology.tateSnakeSeam_opcyclesToCycles_negOne`; here we only build the
two horizontal columns and re-expose the components as `simp` lemmas the assembly
consumes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
variable {T : ShortComplex (Rep k G)}

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateShapiroNegDesc.lean`).
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_TateNormSnakeMorphism
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- The Tate snake input at the `(-1,0)` window: the `ShortComplex.SnakeInput`
obtained by applying the snake lemma to the short exact sequence of Tate
complexes `map_tateComplexFunctor_shortExact hT` at the degree window `(-1,0)`.
Its `L₁` is `opcycles (-1)` and its `L₂` is `cycles 0`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): Tate snake input at the (-1,0) window.
noncomputable abbrev tateNegOneZeroSnake (hT : T.ShortExact) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  HomologicalComplex.HomologySequence.snakeInput
    (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by decide)

/-- **Middle column `f₁` (opcycles at `-1` → coinvariants row).** The `L₁` column
of the `(-1,0)` Tate → norm-complex snake-input morphism.  Each `τ` component is
the bridge iso `tateOpcyclesIsoNegOne : opcycles(-1) ≅ A_G` identifying the Tate
degree-`(-1)` opcycles with the coinvariants row object of `normSnakeInput`; the
two naturality squares are `tateOpcyclesIsoNegOne_naturality`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): (-1,0) snake column f₁ (opcycles→coinvariants).
noncomputable def tateNormSnakeHomF₁ (hT : T.ShortExact) :
    (tateNegOneZeroSnake hT).L₁ ⟶ (normSnakeInput hT).L₁ :=
  ShortComplex.homMk
    (tateOpcyclesIsoNegOne T.X₁).hom
    (tateOpcyclesIsoNegOne T.X₂).hom
    (tateOpcyclesIsoNegOne T.X₃).hom
    (tateOpcyclesIsoNegOne_naturality T.f).symm
    (tateOpcyclesIsoNegOne_naturality T.g).symm

@[simp] lemma tateNormSnakeHomF₁_τ₁ (hT : T.ShortExact) :
    (tateNormSnakeHomF₁ hT).τ₁ = (tateOpcyclesIsoNegOne T.X₁).hom := rfl

@[simp] lemma tateNormSnakeHomF₁_τ₂ (hT : T.ShortExact) :
    (tateNormSnakeHomF₁ hT).τ₂ = (tateOpcyclesIsoNegOne T.X₂).hom := rfl

@[simp] lemma tateNormSnakeHomF₁_τ₃ (hT : T.ShortExact) :
    (tateNormSnakeHomF₁ hT).τ₃ = (tateOpcyclesIsoNegOne T.X₃).hom := rfl

/-- **Middle column `f₂` (cycles at `0` → invariants row).** The `L₂` column of
the `(-1,0)` Tate → norm-complex snake-input morphism.  Each `τ` component is the
bridge iso `tateCyclesIsoZero : cycles(0) ≅ Aᴳ` identifying the Tate degree-`0`
cycles with the invariants row object of `normSnakeInput`; the two naturality
squares are `tateCyclesIsoZero_naturality`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): (-1,0) snake column f₂ (cycles→invariants).
noncomputable def tateNormSnakeHomF₂ (hT : T.ShortExact) :
    (tateNegOneZeroSnake hT).L₂ ⟶ (normSnakeInput hT).L₂ :=
  ShortComplex.homMk
    (tateCyclesIsoZero T.X₁).hom
    (tateCyclesIsoZero T.X₂).hom
    (tateCyclesIsoZero T.X₃).hom
    (tateCyclesIsoZero_naturality T.f).symm
    (tateCyclesIsoZero_naturality T.g).symm

@[simp] lemma tateNormSnakeHomF₂_τ₁ (hT : T.ShortExact) :
    (tateNormSnakeHomF₂ hT).τ₁ = (tateCyclesIsoZero T.X₁).hom := rfl

@[simp] lemma tateNormSnakeHomF₂_τ₂ (hT : T.ShortExact) :
    (tateNormSnakeHomF₂ hT).τ₂ = (tateCyclesIsoZero T.X₂).hom := rfl

@[simp] lemma tateNormSnakeHomF₂_τ₃ (hT : T.ShortExact) :
    (tateNormSnakeHomF₂ hT).τ₃ = (tateCyclesIsoZero T.X₃).hom := rfl

/-- **Objectwise orientation for the assembly `comm₁₂` (f₁ → f₂).** On each object
`A`, the seam square linking `f₁` and `f₂` is exactly
`TateCohomology.tateSnakeSeam_opcyclesToCycles_negOne`: the `f₁`-component
inverse, followed by the Tate `opcyclesToCycles (-1) 0`, equals the vertical norm
`normVert` (`= normCoinvariantsToInvariants`), followed by the `f₂`-component
inverse.  Re-exported here so the assembly `...-2-2-4` can cite it in the
`normSnakeInput`-oriented form (`v₁₂ = normVert`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): (-1,0) seam square f₁ → f₂ (v₁₂ orientation).
lemma tateNormSnakeSeam_comm₁₂ (A : Rep k G) :
    (tateOpcyclesIsoNegOne A).inv ≫ (tateComplex A).opcyclesToCycles (-1) 0
      = normCoinvariantsToInvariants A ≫ (tateCyclesIsoZero A).inv :=
  tateSnakeSeam_opcyclesToCycles_negOne A

end ContinuousCohomology
