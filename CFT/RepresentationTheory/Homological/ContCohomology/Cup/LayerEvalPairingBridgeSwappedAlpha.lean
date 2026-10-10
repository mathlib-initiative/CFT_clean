/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGenRep

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns


/-!
# Part 10/5/3/3/2 (swapped/braided branch): the braided layer evaluation-pairing bridge

This module is the **braided / carrier-on-second-leg mirror** of
`ContinuousCohomology.layerEvalPairing_bridge`
(`CFT/ProfiniteCup/LayerEvalPairingBridge.lean`), supplying the pairing
identification for the SWAPPED-orientation `cupAlpha` layer peel (blueprint
`cor:profinite-cup-pairing-swapped`).

In the swapped orientation the discrete module `M` (`= SA.X₁`) is the **first**
tensor factor at a non-positive Tate degree, and the dualiser
`homRep M C = (groupCohomology.dualSC SA C).X₃` is the **second** factor at a positive degree.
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
  `layerHomApplyMV`, `homApply` — `ContinuousCohomology.HomLayerFinGenRep` /
  `HomLayerFinGen` (`profinite-cup-10-5-3-3-1`).
* `groupCohomology.evalPairing`, `groupCohomology.evalPairing_hom_tmul` —
  `groupCohomology.TateAssocShiftRight`.
* `tensorCoeff`, `fixedRepMap`, `fixedRepMap_val`, `tensorCoeff_hom_apply_tmul` —
  `ContinuousCohomology`.
* `layerUniversalNormsRep`, `layerUniversalNormsSubtype` — `ClassFieldTheory`.
* `Rep.hom_braiding`, `Representation.TensorProduct.comm_apply` — Mathlib.

blueprint.tex prop:profinite-cup-compat (ii), rem:profinite-cup-fingen,
cor:profinite-cup-pairing-swapped
-/

@[expose] public section

open CategoryTheory MonoidalCategory Representation
open TateCohomology (homRep)
open ContinuousCohomology (tensorCoeff tensorCoeff_hom_apply_tmul fixedRepMap)
open ClassFieldTheory (layerUniversalNormsRep layerUniversalNormsSubtype)

namespace ContinuousCohomology

-- `port-source` pinned `attribute [local instance 100001] Submodule.module` (and `Rep.hV2`, dead
-- since `TechDebt.md` §C17) file-wide; the port standard (rule 1) forbids file-level
-- `attribute [local instance]`, so a named local instance carries the same `Submodule.module`
-- datum (idiom of `CFT/ProfiniteCup/DeflationFiberSum.lean`). It is needed by the
-- `TensorProduct.ext'` step below, whose `Module ℤ` slots on the `quotientToInvariants`
-- carriers would otherwise synthesize `AddCommGroup.toIntModule` instead of `hV2`.
noncomputable local instance (priority := 100001) instSubmoduleModuleLEPBSA
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M C : Rep ℤ G) (V : OpenNormalSubgroup G)
  (hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m)

/-- **Braided evaluation pairing on a pure tensor**: the braiding in front of
`groupCohomology.evalPairing` swaps the pure tensor,
`((β_ A (ihom A B)).hom ≫ evalPairing A B) (a ⊗ₜ f) = evalPairing A B (f ⊗ₜ a)`; composed with
`groupCohomology.evalPairing_hom_tmul` it gives the braided evaluation formula `f a`. Stated with
`f` in the `(ihom A).obj B` carrier so that the whole statement is type-correct at the standard
transparency and the proof is a plain `rw` chain. -/
private lemma evalPairing_braiding_hom_tmul {k G' : Type} [CommRing k] [Group G']
    (A B : Rep k G') (a : A.V) (f : ((ihom A).obj B).V) :
    ((β_ A ((ihom A).obj B)).hom ≫ groupCohomology.evalPairing A B).hom (a ⊗ₜ f) =
      (groupCohomology.evalPairing A B).hom (f ⊗ₜ a) := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_braiding,
    Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply]

omit [TotallyDisconnectedSpace G] in
/-- **The braided layer pairing bridge for abstract pairings** (the value-level content of
`layerEvalPairing_bridge_braided`). For any coefficient pairing `p : M ⊗ homRep M C ⟶ C`
acting on pure tensors as evaluation (`hp`) and any pairing
`q : M^V ⊗ homRep (M^V) (N_V C) ⟶ N_V C` acting as `layerHomApplyMV` (`hq`), the
carrier-restricted (on the second leg) coefficient pairing `tensorCoeff ≫ fixedRepMap p`
equals `q ≫ (N_V C ↪ C^V)`.

Stated over abstract pairings typed at `homRep` so that every step is a plain `rw` at the
standard transparency (the braided `evalPairing` instance is typed at `(ihom M).obj C`, which
is `homRep M C` only after unfolding Mathlib's `CategoryTheory.ihom`); the braided mirror of
`layerEvalPairing_bridge_of_pairing`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient identification)
theorem layerEvalPairing_bridge_braided_of_pairing [Module.Finite ℤ M] [Module.Free ℤ M]
    (p : M ⊗ homRep M C ⟶ C)
    (hp : ∀ (m : ↑M) (f : ↑(homRep M C)), p.hom (m ⊗ₜ f) = homApply M C f m)
    (q : Rep.quotientToInvariants M V.toSubgroup ⊗
        homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V) ⟶
          layerUniversalNormsRep C V)
    (hq : ∀ x f, q.hom (x ⊗ₜ f) = layerHomApplyMV M C V f x) :
    MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
          (layerHomFixedRepIso M C V hVfix).hom ≫
        MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
          (layerUniversalNormsSubtype (homRep M C) V) ≫
        tensorCoeff M (homRep M C) V.toSubgroup ≫
          fixedRepMap (M ⊗ (homRep M C)) C p V.toSubgroup
      = q ≫ layerUniversalNormsSubtype C V := by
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
  rw [Representation.IntertwiningMap.tensor_apply, Representation.IntertwiningMap.tensor_apply,
    ClassFieldTheory.fixedRepMap_val, tensorCoeff_hom_apply_tmul, hp, hq]
  simp only [Rep.hom_id, Representation.IntertwiningMap.id_apply]
  -- Identify the LHS via the value-level compat square `layerHomFixedRepIso_compat_apply`,
  -- then reconcile `layerHomMk M V hVfix (x : ↑M) = x`.
  rw [layerHomFixedRepIso_compat_apply M C V hVfix φ (x : ↑M)]
  have hmk : layerHomMk M V hVfix (x : ↑M) = x := Subtype.ext (layerHomMk_coe M V hVfix _)
  rw [hmk]
  rfl

omit [TotallyDisconnectedSpace G] in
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
            ((β_ M (homRep M C)).hom ≫ groupCohomology.evalPairing M C) V.toSubgroup
      = (β_ (Rep.quotientToInvariants M V.toSubgroup)
            (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))).hom ≫
          groupCohomology.evalPairing (Rep.quotientToInvariants M V.toSubgroup)
              (layerUniversalNormsRep C V) ≫
            layerUniversalNormsSubtype C V :=
  -- Instantiate the abstract bridge at the two braided evaluation pairings; the pure-tensor
  -- formulas are `evalPairing_braiding_hom_tmul` then `groupCohomology.evalPairing_hom_tmul`
  -- (over `G` and over `G ⧸ V`). The statement
  -- itself crosses Mathlib's `ihom`/`homRep` spelling (see the helper's docstring).
  layerEvalPairing_bridge_braided_of_pairing M C V hVfix
    ((β_ M (homRep M C)).hom ≫ groupCohomology.evalPairing M C)
    (fun m f =>
      (evalPairing_braiding_hom_tmul M C m f).trans
        (groupCohomology.evalPairing_hom_tmul M C f m))
    _ (fun x f =>
      (evalPairing_braiding_hom_tmul _ _ x f).trans (groupCohomology.evalPairing_hom_tmul _ _ f x))

end ContinuousCohomology
