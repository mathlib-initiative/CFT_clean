/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Basic
import CFT.ProfiniteCup.HomLayerFinGenRep
import CFT.ProfiniteCup.LayerDualColumn
import CFT.ProfiniteCohomology.CupColimit
import CFT.ProfiniteCohomology.TateFunctor
import CFT.ClassFormations.UniversalNormColumns

/-!
# Part 10/5/3/3/2 (swapped/braided branch): the braided layer evaluation-pairing bridge

This module is the **braided / carrier-on-second-leg mirror** of
`CFT.ProfiniteCup.layerEvalPairing_bridge`
(`CFT/ProfiniteCup/LayerEvalPairingBridge.lean`), supplying the pairing
identification for the SWAPPED-orientation `cupAlpha` layer peel (blueprint
`cor:profinite-cup-pairing-swapped`).

In the swapped orientation the discrete module `M` (`= SA.X₁`) is the **first**
tensor factor at a non-positive Tate degree, and the dualiser
`homRep M C = (Cup.dualSC SA C).X₃` is the **second** factor at a positive degree.
Consequently the coefficient pairing is the *braided* evaluation
`(β_ M (homRep M C)).hom ≫ evalPairing M C : M ⊗ homRep M C ⟶ C`, and the carrier
bridge `layerHomFixedRepIso M C V ≫ layerUniversalNormsSubtype (homRep M C) V`
sits on the **second** tensor leg (`𝟙 ⊗ …`) rather than the first.

Restricting the second (internal-Hom) factor along the carrier isomorphism
followed by the target universal-norms inclusion, the two coefficient pairings
become equal *as morphisms* of `Rep ℤ (G ⧸ V)`:

  `(𝟙 ⊗ iso.hom) ≫ (𝟙 ⊗ jHom) ≫ tensorCoeff M (homRep M C) V`
    `≫ fixedRepMap ((β_ M (homRep M C)).hom ≫ evalPairing M C)`
  `= (β_ (M^V) (homRep (M^V) (N_V C))).hom ≫ evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`,

where `jHom = layerUniversalNormsSubtype (homRep M C) V`.  This is the value-level
compatibility square `layerHomFixedRepIso_compat_apply` promoted to a morphism
identity, together with the value formulas for `evalPairing`, `tensorCoeff`,
`fixedRepMap` and the braiding `Rep.hom_braiding` / `TensorProduct.comm_apply`.

## Reuse

* `layerHomFixedRepIso`, `layerHomFixedRepIso_compat_apply`, `layerHomMk`,
  `layerHomApplyMV`, `homApply` — `CFT.ProfiniteCup.HomLayerFinGenRep` /
  `HomLayerFinGen` (`profinite-cup-10-5-3-3-1`).
* `Cup.evalPairing`, `Cup.evalPairing_hom_tmul` — `CFT.Cup.TateAssocShiftRight`.
* `tensorCoeff`, `fixedRepMap`, `fixedRepMap_val`, `tensorCoeff_hom_apply_tmul` —
  `CFT.ProfiniteCohomology`.
* `layerUniversalNormsRep`, `layerUniversalNormsSubtype` — `CFT.ClassFormations`.
* `Rep.hom_braiding`, `Representation.TensorProduct.comm_apply` — Mathlib.

blueprint.tex prop:profinite-cup-compat (ii), rem:profinite-cup-fingen,
cor:profinite-cup-pairing-swapped
-/

open CategoryTheory MonoidalCategory Representation
open CFT.Duality (homRep)
open CFT.ProfiniteCohomology (tensorCoeff tensorCoeff_hom_apply_tmul fixedRepMap)
open CFT.ClassFormations (layerUniversalNormsRep layerUniversalNormsSubtype)

namespace CFT.ProfiniteCup

-- `port-source` pinned `attribute [local instance 100001] Submodule.module` (and `Rep.hV2`, dead
-- since `TechDebt.md` §C17) file-wide; the port standard (rule 1) forbids file-level
-- `attribute [local instance]`, so a named local instance carries the same `Submodule.module`
-- datum (idiom of `CFT/ProfiniteCup/DeflationFiberSum.lean`). It is needed by the
-- `TensorProduct.ext'` step below, whose `Module ℤ` slots on the `quotientToInvariants`
-- carriers would otherwise synthesize `AddCommGroup.toIntModule` instead of `hV2`.
private noncomputable local instance (priority := 100001) instSubmoduleModuleLEPBSA
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M C : Rep ℤ G) (V : OpenNormalSubgroup G)
  (hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m)

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **The braided layer evaluation-pairing morphism bridge** (swapped/`cupAlpha`
branch; consumed by the cohomology-level assembly
`dual-5-2-2-4-3-compat-lc-3-3-2-bridgealpha-1-2`).

The braided / carrier-on-second-leg mirror of `layerEvalPairing_bridge`.  For a
finitely generated `ℤ`-free discrete `G`-module `M` (`= SA.X₁`), a coefficient
`C : Rep ℤ G` and an open normal `V` that fixes `M` (`hVfix`), the *braided*
coefficient pairing used by the swapped finite-layer cup —
`tensorCoeff M (homRep M C) V ≫ fixedRepMap ((β_ M (homRep M C)).hom ≫ evalPairing M C)` —
restricted on its second (internal-Hom) factor along the carrier iso
`layerHomFixedRepIso M C V` followed by the target universal-norms inclusion
`layerUniversalNormsSubtype (homRep M C) V`, equals the braided block 10-5-2
coefficient pairing
`(β_ (M^V) (homRep (M^V) (N_V C))).hom ≫ evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient identification)
-- blueprint.tex rem:profinite-cup-fingen (second-factor carrier re-reading)
-- blueprint.tex cor:profinite-cup-pairing-swapped
theorem layerEvalPairing_bridge_braided [Module.Finite ℤ M] [Module.Free ℤ M] :
    MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
          (layerHomFixedRepIso M C V hVfix).hom ≫
        MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
          (layerUniversalNormsSubtype (homRep M C) V) ≫
        tensorCoeff M (homRep M C) V.toSubgroup ≫
          fixedRepMap (M ⊗ (homRep M C)) C
            ((β_ M (homRep M C)).hom ≫ Cup.evalPairing M C) V.toSubgroup
      = (β_ (Rep.quotientToInvariants M V.toSubgroup)
            (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))).hom ≫
          Cup.evalPairing (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V) ≫
            layerUniversalNormsSubtype C V := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro x φ
  apply Subtype.ext
  -- Evaluate both composites (built from `IntertwiningMap.comp`/`.tensor`) at `x ⊗ₜ φ`
  -- (ORDER: first leg `x : M^V`, second leg `φ : homRep (M^V) (N_V C)`).
  simp only [Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply]
  -- `erw`, not `rw`: `rw` finds no instance of the pattern (the tensor's `Module ℤ` slots on
  -- the `quotientToInvariants` carriers differ syntactically from the lemma's).
  erw [Representation.IntertwiningMap.tensor_apply]
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [CFT.ClassFormations.fixedRepMap_val, tensorCoeff_hom_apply_tmul]
  -- LHS coefficient pairing is the *braided* evaluation over `G`; commute the two legs
  -- (`Rep.hom_braiding` + `TensorProduct.comm_apply`) and reduce the eval to a raw
  -- application.  RHS coefficient pairing is the braided eval over `G ⧸ V`.
  rw [Rep.hom_comp]
  simp only [Representation.IntertwiningMap.comp_apply, Rep.hom_braiding]
  -- `erw`, not `rw`: `rw` reports "did not find an occurrence of the pattern
  -- `(evalPairing ?A ?B).hom (?f ⊗ₜ ?a)`" (same instance mismatch in the `⊗ₜ`).
  erw [CFT.Cup.evalPairing_hom_tmul, CFT.Cup.evalPairing_hom_tmul]
  -- Identify the LHS via the value-level compat square `layerHomFixedRepIso_compat_apply`,
  -- then reconcile `layerHomMk M V hVfix (x : ↑M) = x`.  The RHS is `φ x`, definitionally
  -- `layerHomApplyMV M C V φ x`, so the goal closes by `rfl`.
  change homApply M C _ (x : ↑M) = _
  rw [layerHomFixedRepIso_compat_apply M C V hVfix φ (x : ↑M)]
  have hmk : layerHomMk M V hVfix (x : ↑M) = x := Subtype.ext rfl
  rw [hmk]
  rfl

end CFT.ProfiniteCup
