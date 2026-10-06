/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerDegOneCharCoord
import CFT.Duality.AlgDualPontryagin
import CFT.ClassFormations.FiniteLayerDegOneTNPontryagin

/-!
# Finite-layer coordinate agreement, Pontryagin form (`i = 1`)

Final assembly of `dual-4-3-2-2` (the exact identity consumed by `dual-4-3-2-3`).
Blueprint `cf:nakayama-tate-profinite` (`i = 1`, finite layer) / `tn:nakayama-tate`
at `G ⧸ U₀`.

At a trivial-action open normal `U₀ ◁ G`, the `i = 1` finite-layer both-positive
duality pairing `finiteLayerDualityPairing₁ A C fmC U₀` is the coordinate
expression of the finite-layer Tate–Nakayama isomorphism packaged onto the
Pontryagin dual, `finiteLayerDegOneTNPontryagin A fmC U₀ htriv`
(`CFT/ClassFormations/FiniteLayerDegOneTNPontryagin.lean`), read back through the
algebraic-`ℚ/ℤ` ↔ Pontryagin bridge `algDualPontryaginEquiv`
(`CFT/Duality/AlgDualPontryagin.lean`, `dual-4-3-2-1`):
```
finiteLayerDualityPairing₁ A C fmC U₀ x_U y_U
  = (algDualPontryaginEquiv _).symm (finiteLayerDegOneTNPontryagin A fmC U₀ htriv x_U) y_U .
```

The proof peels the two last legs of the `.trans` chain defining
`finiteLayerDegOneTNPontryagin`
(`… ≫ charModAddCongr (Ĥ¹ ≅ H¹) ≫ characterModulePontryaginDualAddEquiv`)
against `algDualPontryaginEquiv`:

* `algDualPontryaginEquiv M` and `characterModulePontryaginDualAddEquiv M` are the
  *same* additive equivalence (both are
  `MulEquiv.toAdditiveRight (characterModulePontryaginDualEquiv M)`; their stated
  types differ only by the defeq `QModZ = AddCircle (1 : ℚ)`), so
  `(algDualPontryaginEquiv M).symm ∘ characterModulePontryaginDualAddEquiv M` is the
  identity — this is the `dual-4-3-2-1` coherence of the route step 1;
* what remains is the `charModAddCongr (Ĥ¹ ≅ H¹)` reindexing of the
  `CharacterModule`-form coordinate agreement `dual-4-3-2-2-1`
  (`finiteLayerDualityPairing₁_eq_charCoord`), which supplies the value at the
  `Ĥ¹ ≅ H¹` image of `y_U`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (`i = 1`, finite layer)
/ `tn:nakayama-tate` at the finite quotient `G ⧸ U₀`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology
open CFT.ProfiniteCohomology (characterModulePontryaginDualEquiv)
open CFT.ClassFormations
  (FormationModule finiteLayerDegOneTNCharacterModule
    homFixedLayerDegreeOneCoeffTransport
    finiteLayerDegOneTNPontryagin charModAddCongr characterModulePontryaginDualAddEquiv
    finite_degOneALayer)

namespace CFT.Duality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Mark the heavy choice-based / cohomological building blocks `local irreducible` so
-- that the definitional unfolding of `finiteLayerDegOneTNPontryagin` compares its legs
-- as *atoms*: without this, `isDefEq` tries to `whnf` the `Fintype.ofFinite`-based
-- `characterModulePontryaginDualEquiv` and the layer isos, which blows the heartbeat
-- budget.  As atoms the two sides of the coordinate identity are structurally equal.
omit [TotallyDisconnectedSpace G] in
attribute [local irreducible] CFT.ProfiniteCohomology.characterModulePontryaginDualEquiv
  CFT.ClassFormations.finiteLayerDegOneTNCharacterModule
  CFT.ClassFormations.homFixedLayerDegreeOneCoeffTransport
  CFT.Foundations.tateCohomologyIsoGroupCohomology in
set_option maxRecDepth 4000 in
-- blueprint.tex cf:nakayama-tate-profinite (i = 1) / tn:nakayama-tate (Pontryagin form)
/-- **Finite-layer coordinate agreement in Pontryagin form** (`i = 1`)
(`cf:nakayama-tate-profinite`, `i = 1`; `tn:nakayama-tate` at `G ⧸ U₀`).

Let `A : Rep ℤ G` be f.g. `ℤ`-free, `C` a formation module, and `U₀ ◁ G` open
normal acting trivially on `A` (`A^{U₀} = A`).  The finite-layer both-positive
duality pairing `finiteLayerDualityPairing₁ A C fmC U₀` agrees pointwise with the
Pontryagin-packaged finite Tate–Nakayama isomorphism
`finiteLayerDegOneTNPontryagin A fmC U₀ htriv`, read back through the finite
algebraic-`ℚ/ℤ` ↔ Pontryagin bridge `(algDualPontryaginEquiv _).symm` and applied
to the second coordinate `y_U`.

This is the exact identity written in the parent `dual-4-3-2-2` deliverable and
consumed by the stationary-limit assembly `dual-4-3-2-3`. -/
theorem finiteLayerDualityPairing₁_eq_pontryagin
    (A C : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (fmC : FormationModule C) (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x_U : groupCohomology (Rep.quotientToInvariants (homRep A C) (U₀ : Subgroup G))
      (1 : ℤ).toNat)
    (y_U : groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) (1 : ℤ).toNat) :
    letI : TopologicalSpace (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
      ⊥
    haveI : DiscreteTopology
        (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := ⟨rfl⟩
    haveI : Finite (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
      finite_degOneALayer A fmC U₀
    finiteLayerDualityPairing₁ A C fmC U₀ x_U y_U
      = (algDualPontryaginEquiv
            (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)).symm
          (finiteLayerDegOneTNPontryagin A fmC U₀ htriv x_U) y_U := by
  classical
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  let : TopologicalSpace (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := ⊥
  have : DiscreteTopology (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    ⟨rfl⟩
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp (U₀ : Subgroup G).subtype))
  have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U₀ : Subgroup G).subtype))).mpr hFG using 2
    exact Subsingleton.elim _ _
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the
  -- default since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2; exact Subsingleton.elim _ _)
  have hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  have hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  have hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) :=
    Module.free_of_finite_type_torsion_free'
  have hMfin : Finite (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    finite_degOneALayer A fmC U₀
  -- Unfold the Pontryagin packaging (four-leg `.trans` chain) applied to `x_U` into its
  -- last two legs `charModAddCongr (Ĥ¹ ≅ H¹)` and `characterModulePontryaginDualAddEquiv`.
  have hunfold : finiteLayerDegOneTNPontryagin A fmC U₀ htriv x_U
      = characterModulePontryaginDualAddEquiv
          (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)
          (charModAddCongr
              (CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toAddEquiv
            (finiteLayerDegOneTNCharacterModule A fmC U₀
              (homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x_U))) := by
    simp only [finiteLayerDegOneTNPontryagin, AddEquiv.trans_apply]
  -- `algDualPontryaginEquiv M` and `characterModulePontryaginDualAddEquiv M` are the
  -- *same* additive equivalence `MulEquiv.toAdditiveRight (characterModulePontryaginDualEquiv M)`;
  -- their stated types differ only by the defeq `QModZ = AddCircle (1 : ℚ)`, so
  -- `.symm` cancels the last leg (`dual-4-3-2-1` coherence, route step 1).
  have hcancel : ∀ X : CharacterModule
        (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1),
      (algDualPontryaginEquiv
          (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)).symm
          (characterModulePontryaginDualAddEquiv
            (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) X) = X := by
    intro X
    change (MulEquiv.toAdditiveRight
            (characterModulePontryaginDualEquiv
              (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1))).symm
          (MulEquiv.toAdditiveRight
            (characterModulePontryaginDualEquiv
              (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)) X) = X
    exact AddEquiv.symm_apply_apply _ X
  rw [finiteLayerDualityPairing₁_eq_charCoord A C fmC U₀ htriv x_U y_U, hunfold, hcancel]
  rfl

end CFT.Duality
