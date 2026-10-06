/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FiniteLayerDegOneTNChar
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNat

/-!
# Pointwise value formula for `finiteLayerDegOneTNCharacterModule`

This module records the *evaluation formula* for the finite-layer degree-`1`
Tate–Nakayama `CharacterModule`-form isomorphism
`finiteLayerDegOneTNCharacterModule A fm U₀`
(`CFT/ClassFormations/FiniteLayerDegOneTNChar.lean`), unfolding
`finiteLayerDegOneTNCharacterModule = tnDualCharacterModuleAddEquiv`
(`= (tnDualCharacterModuleIso …).toLinearEquiv.toAddEquiv`) down to the invariant
map `invTop` composed with the Nakayama cup pairing.

The key observation is that at the finite quotient `G ⧸ U₀`, degree `i = 1`, the
`CharacterModule`-form iso `tnDualCharacterModuleIso` is *definitionally* the
general-`i` iso `nakayamaTateDualIso`
(`CFT/ClassFormations/FiniteNakayamaTatePontryagin.lean`): both are assembled from
the same Tate–Nakayama adjoint `nakayamaAdjoint`, the same invariant-map/torsion
identification `invTop › zmodQZTorsionEquiv`, and the same `CharacterModule`
codomain bookkeeping (`homLinearEquiv › torsionArrowEquiv › qArrowCharEquiv`).  We
therefore reduce to the already-established value formula
`nakayamaTateDualIso_toAddEquiv_apply`
(`CFT/ClassFormations/FiniteNakayamaTatePontryaginNat.lean`).

This is the RHS route bridge (`dual-4-3-2-2-1-1`) of the finite-layer coordinate
agreement `dual-4-3-2-2-1`.

## Deliverables

* `CFT.ClassFormations.finiteLayerDegOneTNCharacterModule_apply_apply` — the
  pointwise value formula:
  `finiteLayerDegOneTNCharacterModule A fm U₀ z y'`
    `= qModAddCircleEquiv (zmodQZ (invTop C₀ … (eqToHom … (nakayamaPairing C₀ A₀ 1 (z ⊗ₜ y')))))`.

Note: `CharacterModule X = X →+ AddCircle (1:ℚ)`, and `AddCircle (1:ℚ)` unfolds to
`ℚ ⧸ AddSubgroup.zmultiples (1:ℚ) = QModZ` (`AxiomsSubstrate.lean`), so the
character value already lands in `QModZ` — no separate `ℚ/ℤ` bridge is needed.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology
open CFT.FiniteReciprocity (invTop zmodQZ)

namespace CFT.ClassFormations


section Layer

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- Finite refactor (FACT-1): the uniform `Fintype.ofFinite` local instance lets the
-- proof derive `Finite (G ⧸ U₀)` through the profinite (`CompactSpace`) path, so the
-- former `omit [CompactSpace G] [TotallyDisconnectedSpace G]` is no longer valid here.
omit [TotallyDisconnectedSpace G] in
/-- **Pointwise value formula for `finiteLayerDegOneTNCharacterModule`**
(`cf:nakayama-tate-profinite`, `i = 1`; `tn:nakayama-tate` dual form at `G ⧸ U₀`).

For an open normal `U₀ ◁ G` acting trivially on the f.g. `ℤ`-free discrete
`G`-module `A`, with `C` a formation module, write `A₀ = Rep.quotientToInvariants A U₀`,
`C₀ = Rep.quotientToInvariants C U₀`.  The `CharacterModule`-form finite Tate–Nakayama iso
`finiteLayerDegOneTNCharacterModule A fm U₀`, evaluated at a class
`z : Ĥ¹(G/U₀, Hom(A₀,C₀))` and then applied to `y' : Ĥ¹(G/U₀, A₀)`, equals the
codomain-identification (`qModAddCircleEquiv › zmodQZ`) of the whole-group
invariant map `invTop` applied to the Nakayama cup pairing
`nakayamaPairing C₀ A₀ 1 (z ⊗ₜ y')` (reindexed to `Ĥ²(G/U₀, C₀)` by the terminal
`eqToHom`).  This is the definitional unfolding of
`finiteLayerDegOneTNCharacterModule = tnDualCharacterModuleAddEquiv`, reduced to
the general-`i` value formula `nakayamaTateDualIso_toAddEquiv_apply`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — RHS value formula, i = 1 finite layer
lemma finiteLayerDegOneTNCharacterModule_apply_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    [Finite (G ⧸ (U₀ : Subgroup G))] [DecidableEq (G ⧸ (U₀ : Subgroup G))]
    (z : ↥(tateCohomology
        ((Rep.ihom (Rep.quotientToInvariants A (U₀ : Subgroup G))).obj
          (Rep.quotientToInvariants C (U₀ : Subgroup G))) 1))
    (y' : ↥(tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)) :
    finiteLayerDegOneTNCharacterModule A fm U₀ z y'
      = qModAddCircleEquiv
          (zmodQZ (G := G ⧸ (U₀ : Subgroup G))
            (invTop (Rep.quotientToInvariants C (U₀ : Subgroup G))
                (fundamentalCocycleLayer fm U₀.toOpenSubgroup)
                (fm.isClassModule_fixed U₀.toOpenSubgroup)
                (fundamentalCocycleLayer_isFundamental fm U₀.toOpenSubgroup)
              ((eqToHom (show
                    tateCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) (1 + (2 - 1))
                      = tateCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2 from by
                    norm_num)).hom
                ((nakayamaPairing (Rep.quotientToInvariants C (U₀ : Subgroup G))
                    (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).hom (z ⊗ₜ[ℤ] y'))))) := by
  classical
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  -- `A^{U₀} = Rep.quotientToInvariants A U₀` is f.g. `ℤ`-free (same derivation as
  -- `finiteLayerDegOneTNCharacterModule`).
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp (U₀ : Subgroup G).subtype))
  have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U₀ : Subgroup G).subtype))).mpr hFG using 2
    first | rfl | exact Subsingleton.elim _ _
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
  -- since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by
        convert (inferInstance : Module.IsTorsionFree ℤ A) using 2
        exact Subsingleton.elim _ _)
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
  -- Class-module / fundamental-class inputs for `G/U₀`.
  have hC : IsClassModule (Rep.quotientToInvariants C (U₀ : Subgroup G)) :=
    fm.isClassModule_fixed U₀.toOpenSubgroup
  have hγ := fundamentalCocycleLayer_isFundamental fm U₀.toOpenSubgroup
  -- `finiteLayerDegOneTNCharacterModule = h21 ▸ tnDualCharacterModuleAddEquiv …`
  -- and `tnDualCharacterModuleIso = nakayamaTateDualIso` are definitional; the
  -- `h21 : (2:ℤ) - 1 = 1` cast is a `rfl`-cast (`(2:ℤ) - 1` defeq `1`), so the
  -- value is the general-`i` value at `i = 1`.
  have hval : finiteLayerDegOneTNCharacterModule A fm U₀ z y'
      = (nakayamaTateDualIso (Rep.quotientToInvariants C (U₀ : Subgroup G))
            (fundamentalCocycleLayer fm U₀.toOpenSubgroup) hC hγ
            (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toAddEquiv z y' :=
    rfl
  rw [hval, nakayamaTateDualIso_toAddEquiv_apply]

end Layer

end CFT.ClassFormations
