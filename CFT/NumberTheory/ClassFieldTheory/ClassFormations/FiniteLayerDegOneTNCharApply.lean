/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDegOneTNChar

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat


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

* `ClassFieldTheory.finiteLayerDegOneTNCharacterModule_apply_apply` — the
  pointwise value formula:
  `finiteLayerDegOneTNCharacterModule A fm U₀ z y'`
    `= qModAddCircleEquiv (zmodQZ (invTop C₀ … (eqToHom … (nakayamaPairing C₀ A₀ 1 (z ⊗ₜ y')))))`.

Note: `CharacterModule X = X →+ AddCircle (1:ℚ)`, and `AddCircle (1:ℚ)` unfolds to
`ℚ ⧸ AddSubgroup.zmultiples (1:ℚ) = QModZ` (`AxiomsSubstrate.lean`), so the
character value already lands in `QModZ` — no separate `ℚ/ℤ` bridge is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  TateCohomology TateCohomology groupCohomology
open ClassFieldTheory (invTop zmodQZ)

namespace ClassFieldTheory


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
  -- `A^{U₀} = Rep.quotientToInvariants A U₀` is f.g. `ℤ`-free (as in
  -- `finiteLayerDegOneTNCharacterModule`).
  have := finite_quotientToInvariants A (U₀ : Subgroup G)
  have := free_quotientToInvariants A (U₀ : Subgroup G)
  -- `finiteLayerDegOneTNCharacterModule` is the `i = 1` value of the general
  -- `nakayamaTateDualIso` (`finiteLayerDegOneTNCharacterModule_apply`).
  rw [finiteLayerDegOneTNCharacterModule_apply, nakayamaTateDualIso_toAddEquiv_apply]

end Layer

end ClassFieldTheory
