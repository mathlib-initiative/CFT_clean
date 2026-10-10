/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeInputHomNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNormSnakeMorphism

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeSeamMorphism



/-!
# Assembly of the `(-1,0)` Tate → norm snake-input morphism `φ`

For a finite group `G` and a short exact sequence `T` of `Rep k G`, this module
assembles the four columns

* `f₀ = normSnakeInputHomL₀`      (`NormSnakeInputHomNegOne.lean`),
* `f₁ = tateNormSnakeHomF₁`,
* `f₂ = tateNormSnakeHomF₂`       (`TateNormSnakeMorphism.lean`),
* `f₃ = snakeInputHomNegOneL₃`    (`NormSnakeSeamMorphism.lean`)

into the morphism of snake inputs

    `tateNormSnakeInputHom hT :`
      `(HomologySequence.snakeInput (map_tateComplexFunctor_shortExact hT) (-1) 0 _).Hom`
        `(normSnakeInput hT)`,

the `(-1,0)`-window analogue of `TateCohomology.tateSnakeInputHom`
(`CFT/Foundations/Tate.lean`).  The three commutation squares are:

* `comm₀₁` — the homology(-1) → opcycles(-1) seam, reduced per object via
  `ShortComplex.hom_ext` to `kernelBridgeNegOne_hom_ι` + the Foundations seam
  lemma `tateNegOneToH0_H0Iso_hom`;
* `comm₁₂` — the reuse of `TateCohomology.tateSnakeSeam_opcyclesToCycles_negOne`
  per object (packaged here as `tateNormSnakeSeam_comm₁₂`);
* `comm₂₃` — the cycles(0) → homology(0) seam, reduced per object to the seam
  lemma `tateComplex_homologyπ_zero_eq` (degree-`0` cycles↔homology coherence).

This is `profinite-cohom-5-2-1-1-1-1-3-1-1-2-2-4`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteSnakeInputHom (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section Seams

variable {T : ShortComplex (Rep k G)}

/-- The Tate snake input at the `(-1,0)` window used as the source of the
assembled morphism `φ`. -/
noncomputable abbrev tateSnakeNegOneZero (hT : T.ShortExact) :
    ShortComplex.SnakeInput (ModuleCat.{u} k) :=
  HomologicalComplex.HomologySequence.snakeInput
    (TateCohomology.map_tateComplexFunctor_shortExact hT) (-1) 0 (by simp)

/-- **Per-object `comm₀₁` seam identity.** The kernel bridge composed with the
categorical kernel inclusion agrees with the Tate homology→opcycles map followed
by the degree-`(-1)` opcycles seam iso.  This is `kernelBridgeNegOne_hom_ι`
(the public inclusion form of the bridge) glued to the Foundations seam lemma
`tateNegOneToH0_H0Iso_hom`. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, comm₀₁ per object)
lemma tateNormSnake_comm₀₁_seam (A : Rep k G) :
    (kernelBridgeNegOne A).hom ≫ kernel.ι (normCoinvariantsToInvariants A)
      = (tateComplex A).homologyι (-1) ≫ (tateOpcyclesIsoNegOne A).hom := by
  rw [kernelBridgeNegOne_hom_ι]
  exact tateNegOneToH0_H0Iso_hom A

-- Length (~55 lines): necessary with the present constructions — `tateCyclesIsoZero`
-- (Foundations) and `tateCohomologyZeroIso` (TateCohomologyZero) present degree `0` through two
-- independently built short-complex isos, and the proof reconciles them factor by factor
-- (`hbridge`: the quotient presentation; `hAG`: the into-`Aᴳ` identity).  Neither sub-identity
-- has a second consumer, so extracting them buys nothing; the construction-level fix is to build
-- both presentations from one degree-`0` short-complex iso, which is a Foundations restructure,
-- not a port step.  The strategy is not circular (both sides are unfolded definitions).
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, comm₂₃ per object)
set_option backward.isDefEq.respectTransparency false in
/-- **The degree-`0` cycles↔homology seam coherence.** The Tate homology
projection `homologyπ 0 : cycles(0) ↠ Ĥ⁰(G, A)` is the degree-`0` cycles seam iso
`tateCyclesIsoZero A : cycles(0) ≅ Aᴳ` followed by the canonical surjection
`tateZeroπ A : Aᴳ ↠ Ĥ⁰(G, A)`.  This is the degree-`0` analogue of
`TateCohomology.tateCyclesIsoPosOne_inv_homologyπ`, reconciling the cycles
presentation `tateCyclesIsoZero` (`CFT/Foundations/Tate.lean`) with the
homology-quotient presentation `tateCohomologyZeroIso`
(`CFT/ProfiniteCohomology/TateCohomologyZero.lean`) underlying `tateZeroπ`; it is
the component identity underlying the `comm₂₃` square. -/
lemma tateComplex_homologyπ_zero_eq (A : Rep k G) :
    (tateComplex A).homologyπ 0 = (tateCyclesIsoZero A).hom ≫ tateZeroπ A := by
  have key : (tateComplex A).homologyπ 0 ≫ (tateCohomologyZeroIso A).hom
      = (tateCyclesIsoZero A).hom ≫ ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) := by
    conv_lhs => rw [tateCohomologyZeroIso]
    simp only [Iso.trans_hom, ShortComplex.homologyMapIso_hom]
    rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homologyπ_naturality_assoc,
      ShortComplex.π_moduleCatCyclesIso_hom_assoc]
    conv_rhs => rw [tateCyclesIsoZero]
    simp only [Iso.trans_hom, Category.assoc]
    -- Both sides start with the shared `cyclesIsoSc'`; reduce to the tail identity.
    -- Split `moduleCatLeftHomologyData.π ≫ (Quotient.equiv …).symm` (a quotient
    -- projection followed by the presentation iso) as `ofHom e.symm ≫ mkQ N`.
    -- Spell `Submodule.Quotient.equiv _ _` exactly as `tateCohomologyZeroIso` does in this
    -- repository, so the inner `LinearEquiv.ofEq` elaborates against the same presentation
    -- (`ker (d₀₁ A).hom`) as the goal and the `rw [hbridge]` below matches syntactically.
    have hbridge :
        (normShortComplexZero A).moduleCatLeftHomologyData.π
          ≫ (Submodule.Quotient.equiv _ _
              (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
              (normSubmodule_map_ofEq A)).symm.toModuleIso.hom
          = ModuleCat.ofHom
              (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A)).symm.toLinearMap
            ≫ ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) := by
      ext x
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, ShortComplex.moduleCatLeftHomologyData_π_hom]
      rfl
    -- The into-`Aᴳ` identity underlying the whole coherence.
    have hAG :
        ShortComplex.cyclesMap (tateComplexScZeroIso A).hom
            ≫ (normShortComplexZero A).moduleCatCyclesIso.hom
            ≫ ModuleCat.ofHom
                (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A)).symm.toLinearMap
          = (tateSC0 A).cyclesIsoKernel.hom ≫ (tateKer0Iso A).hom := by
      have : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
        (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
      refine (cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype)).1 ?_
      simp only [Category.assoc, tateKer0Iso_hom_subtype]
      rw [ShortComplex.cyclesIsoKernel_hom, kernel.lift_ι_assoc]
      have hi :
          ModuleCat.ofHom
              (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A)).symm.toLinearMap
            ≫ ModuleCat.ofHom A.ρ.invariants.subtype
            = (normShortComplexZero A).moduleCatLeftHomologyData.i := by
        ext x; rfl
      rw [hi, ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i]
      rfl
    rw [hbridge, reassoc_of% hAG]
  rw [tateZeroπ, ← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, comm₂₃ per object)
set_option backward.isDefEq.respectTransparency false in
/-- **Per-object `comm₂₃` seam identity.** The degree-`0` cycles seam iso followed
by the cokernel projection of the norm agrees with the Tate homology projection
followed by the cokernel presentation `tateZeroCokernelIso` (inverse).  Obtained
from `tateComplex_homologyπ_zero_eq` and `tateZeroπ_comp_tateZeroCokernelIso_inv`. -/
lemma tateNormSnake_comm₂₃_seam (A : Rep k G) :
    (tateCyclesIsoZero A).hom ≫ cokernel.π (normCoinvariantsToInvariants A)
      = (tateComplex A).homologyπ 0 ≫ (tateZeroCokernelIso A).inv := by
  rw [tateComplex_homologyπ_zero_eq, Category.assoc, tateZeroπ_comp_tateZeroCokernelIso_inv]

/-- **Per-object `comm₁₂` seam identity (hom orientation).** The degree-`(-1)`
opcycles seam iso followed by the norm agrees with the Tate `opcyclesToCycles`
followed by the degree-`0` cycles seam iso.  This is the hom-oriented form of the
reused `TateCohomology.tateSnakeSeam_opcyclesToCycles_negOne`. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, comm₁₂ per object)
lemma tateNormSnake_comm₁₂_seam (A : Rep k G) :
    (tateOpcyclesIsoNegOne A).hom ≫ normCoinvariantsToInvariants A
      = (tateComplex A).opcyclesToCycles (-1) 0 ≫ (tateCyclesIsoZero A).hom := by
  have h := tateSnakeSeam_opcyclesToCycles_negOne A
  rw [← cancel_mono (tateCyclesIsoZero A).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← h, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp]

/-- The norm-side `v₂₃` component compatibility with the objectwise cokernel
presentation `normSnakeL₃X₁Iso`: the snake `v₂₃ = cokernel.π (normVert T)`
component at `X₁`, followed by the presentation iso, is the objectwise
`cokernel.π N_{X₁}`. -/
lemma normSnakeL₃X₁Iso_v₂₃ (hT : T.ShortExact) :
    (normSnakeInput hT).v₂₃.τ₁ ≫ (normSnakeL₃X₁Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₁) := by
  change ShortComplex.π₁.map (cokernel.π (normVert T))
      ≫ (PreservesCokernel.iso ShortComplex.π₁ (normVert T)).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₁)
  rw [PreservesCokernel.π_iso_hom]
  rfl

lemma normSnakeL₃X₂Iso_v₂₃ (hT : T.ShortExact) :
    (normSnakeInput hT).v₂₃.τ₂ ≫ (normSnakeL₃X₂Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₂) := by
  change ShortComplex.π₂.map (cokernel.π (normVert T))
      ≫ (PreservesCokernel.iso ShortComplex.π₂ (normVert T)).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₂)
  rw [PreservesCokernel.π_iso_hom]
  rfl

lemma normSnakeL₃X₃Iso_v₂₃ (hT : T.ShortExact) :
    (normSnakeInput hT).v₂₃.τ₃ ≫ (normSnakeL₃X₃Iso hT).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₃) := by
  change ShortComplex.π₃.map (cokernel.π (normVert T))
      ≫ (PreservesCokernel.iso ShortComplex.π₃ (normVert T)).hom
      = cokernel.π (normCoinvariantsToInvariants T.X₃)
  rw [PreservesCokernel.π_iso_hom]
  rfl

end Seams

section Assembly

variable {T : ShortComplex (Rep k G)} (hT : T.ShortExact)

-- blueprint.tex profinite-cohom:tate-les ((-1,0) Tate → norm snake-input morphism)
set_option backward.isDefEq.respectTransparency false in
/-- **The `(-1,0)` Tate → norm snake-input morphism `φ`.** Assembles the four
columns `f₀..f₃` into a `ShortComplex.SnakeInput.Hom` from the Tate snake input at
the `(-1,0)` window to `normSnakeInput hT`, with the three commutation squares. -/
noncomputable def tateNormSnakeInputHom :
    (tateSnakeNegOneZero hT).Hom (normSnakeInput hT) where
  f₀ := normSnakeInputHomL₀ hT
  f₁ := tateNormSnakeHomF₁ hT
  f₂ := tateNormSnakeHomF₂ hT
  f₃ := snakeInputHomNegOneL₃ hT
  comm₀₁ := by
    apply ShortComplex.hom_ext
    · change (normSnakeInputHomL₀τ₁ hT) ≫ (normSnakeInput hT).v₀₁.τ₁
        = (tateComplex T.X₁).homologyι (-1) ≫ (tateOpcyclesIsoNegOne T.X₁).hom
      rw [normSnakeInputHomL₀τ₁, Category.assoc, ← normSnakeL₀X₁Iso_hom_ι hT,
        ← Category.assoc (normSnakeL₀X₁Iso hT).inv, Iso.inv_hom_id, Category.id_comp]
      exact tateNormSnake_comm₀₁_seam T.X₁
    · change (normSnakeInputHomL₀τ₂ hT) ≫ (normSnakeInput hT).v₀₁.τ₂
        = (tateComplex T.X₂).homologyι (-1) ≫ (tateOpcyclesIsoNegOne T.X₂).hom
      rw [normSnakeInputHomL₀τ₂, Category.assoc, ← normSnakeL₀X₂Iso_hom_ι hT,
        ← Category.assoc (normSnakeL₀X₂Iso hT).inv, Iso.inv_hom_id, Category.id_comp]
      exact tateNormSnake_comm₀₁_seam T.X₂
    · change (normSnakeInputHomL₀τ₃ hT) ≫ (normSnakeInput hT).v₀₁.τ₃
        = (tateComplex T.X₃).homologyι (-1) ≫ (tateOpcyclesIsoNegOne T.X₃).hom
      rw [normSnakeInputHomL₀τ₃, Category.assoc, ← normSnakeL₀X₃Iso_hom_ι hT,
        ← Category.assoc (normSnakeL₀X₃Iso hT).inv, Iso.inv_hom_id, Category.id_comp]
      exact tateNormSnake_comm₀₁_seam T.X₃
  comm₁₂ := by
    apply ShortComplex.hom_ext
    · change (tateOpcyclesIsoNegOne T.X₁).hom ≫ normCoinvariantsToInvariants T.X₁
        = (tateComplex T.X₁).opcyclesToCycles (-1) 0 ≫ (tateCyclesIsoZero T.X₁).hom
      exact tateNormSnake_comm₁₂_seam T.X₁
    · change (tateOpcyclesIsoNegOne T.X₂).hom ≫ normCoinvariantsToInvariants T.X₂
        = (tateComplex T.X₂).opcyclesToCycles (-1) 0 ≫ (tateCyclesIsoZero T.X₂).hom
      exact tateNormSnake_comm₁₂_seam T.X₂
    · change (tateOpcyclesIsoNegOne T.X₃).hom ≫ normCoinvariantsToInvariants T.X₃
        = (tateComplex T.X₃).opcyclesToCycles (-1) 0 ≫ (tateCyclesIsoZero T.X₃).hom
      exact tateNormSnake_comm₁₂_seam T.X₃
  comm₂₃ := by
    apply ShortComplex.hom_ext
    · change (tateCyclesIsoZero T.X₁).hom ≫ (normSnakeInput hT).v₂₃.τ₁
        = (tateComplex T.X₁).homologyπ 0 ≫ (snakeInputHomNegOneL₃ hT).τ₁
      rw [snakeInputHomNegOneL₃_τ₁, ← cancel_mono (normSnakeL₃X₁Iso hT).hom]
      simp only [Category.assoc, normSnakeL₃X₁Iso_v₂₃, Iso.inv_hom_id, Category.comp_id]
      exact tateNormSnake_comm₂₃_seam T.X₁
    · change (tateCyclesIsoZero T.X₂).hom ≫ (normSnakeInput hT).v₂₃.τ₂
        = (tateComplex T.X₂).homologyπ 0 ≫ (snakeInputHomNegOneL₃ hT).τ₂
      rw [show (snakeInputHomNegOneL₃ hT).τ₂
            = (tateZeroCokernelIso T.X₂).inv ≫ (normSnakeL₃X₂Iso hT).inv from rfl,
        ← cancel_mono (normSnakeL₃X₂Iso hT).hom]
      simp only [Category.assoc, normSnakeL₃X₂Iso_v₂₃, Iso.inv_hom_id, Category.comp_id]
      exact tateNormSnake_comm₂₃_seam T.X₂
    · change (tateCyclesIsoZero T.X₃).hom ≫ (normSnakeInput hT).v₂₃.τ₃
        = (tateComplex T.X₃).homologyπ 0 ≫ (snakeInputHomNegOneL₃ hT).τ₃
      rw [show (snakeInputHomNegOneL₃ hT).τ₃
            = (tateZeroCokernelIso T.X₃).inv ≫ (normSnakeL₃X₃Iso hT).inv from rfl,
        ← cancel_mono (normSnakeL₃X₃Iso hT).hom]
      simp only [Category.assoc, normSnakeL₃X₃Iso_v₂₃, Iso.inv_hom_id, Category.comp_id]
      exact tateNormSnake_comm₂₃_seam T.X₃

/-- **Component identity `φ.f₀.τ₃`** consumed by the final seam lemma via
`SnakeInput.naturality_δ`: the kernel bridge composed with the inverse objectwise
kernel presentation. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, f₀.τ₃ identity)
theorem tateNormSnakeInputHom_f₀_τ₃ :
    (tateNormSnakeInputHom hT).f₀.τ₃
      = (kernelBridgeNegOne T.X₃).hom ≫ (normSnakeL₀X₃Iso hT).inv :=
  normSnakeInputHomL₀_τ₃ hT

/-- **Component identity `φ.f₃.τ₁`** consumed by the final seam lemma via
`SnakeInput.naturality_δ`: the inverse degree-`0` cokernel presentation composed
with the inverse objectwise cokernel presentation. -/
-- blueprint.tex profinite-cohom:tate-les ((-1,0) snake morphism, f₃.τ₁ identity)
theorem tateNormSnakeInputHom_f₃_τ₁ :
    (tateNormSnakeInputHom hT).f₃.τ₁
      = (tateZeroCokernelIso T.X₁).inv ≫ (normSnakeL₃X₁Iso hT).inv :=
  snakeInputHomNegOneL₃_τ₁ hT

end Assembly

end ContinuousCohomology
