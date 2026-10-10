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
# Part 10/5/3/3/2: the layer evaluation-pairing morphism bridge

This module supplies the **pairing-identification** content (bullet 3 of the
`profinite-cup-10-5-3-3-2` route): a single `Rep ℤ (G ⧸ V)`-morphism identity
that reconciles the coefficient pairing used by `profiniteLayerCup` (namely
`tensorCoeff ≫ fixedRepMap (evalPairing M C)`, restricted to the finite carrier
`Rep.quotientToInvariants (homRep M C) V` on the first factor) with the block 10-5-2 coefficient
pairing `evalPairing (Rep.quotientToInvariants M V) (N_V C) ≫ (N_V C ↪ C^V)` used in
`tateCup_layerUniversalNorms_delta_both_eval_pushC`.

Restricting the first (internal-Hom) factor along the carrier isomorphism
`layerHomFixedRepIso M C V` (`profinite-cup-10-5-3-3-1`) followed by the target
universal-norms inclusion `layerUniversalNormsSubtype (homRep M C) V`, the two
coefficient pairings become equal *as morphisms* of `Rep ℤ (G ⧸ V)`:

  `(iso.hom ⊗ 𝟙) ≫ (jHom ⊗ 𝟙) ≫ tensorCoeff ≫ fixedRepMap (evalPairing M C)`
    `= evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`,

where `jHom = layerUniversalNormsSubtype (homRep M C) V`.  This is the
value-level compatibility square `layerHomFixedRepIso_compat_apply` promoted from
elements to a morphism identity, together with the value formulas for
`evalPairing`, `tensorCoeff` and `fixedRepMap`.

## Reuse

* `layerHomFixedRepIso`, `layerHomFixedRepIso_compat_apply`, `layerHomMk`,
  `layerHomApplyMV`, `homApply` — `ContinuousCohomology.HomLayerFinGenRep` /
  `HomLayerFinGen` (`profinite-cup-10-5-3-3-1`).
* `groupCohomology.evalPairing` — `groupCohomology.TateAssocShiftRight` (`cup:delta-both-tate` (b)).
* `tensorCoeff`, `fixedRepMap`, `fixedRepMap_val`, `tensorCoeff_hom_apply_tmul` —
  `ContinuousCohomology`.
* `layerUniversalNormsRep`, `layerUniversalNormsSubtype` — `ClassFieldTheory`.

blueprint.tex prop:profinite-cup-compat (ii), rem:profinite-cup-fingen,
cor:profinite-cup-pairing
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
noncomputable local instance (priority := 100001) instSubmoduleModuleLEPB
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (M C : Rep ℤ G) (V : OpenNormalSubgroup G)
  (hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m)

omit [TotallyDisconnectedSpace G] in
/-- **The layer pairing bridge for abstract pairings** (the value-level content of
`layerEvalPairing_bridge`). For any coefficient pairing `p : homRep M C ⊗ M ⟶ C` acting
on pure tensors as evaluation (`hp`) and any pairing
`q : homRep (M^V) (N_V C) ⊗ M^V ⟶ N_V C` acting as `layerHomApplyMV` (`hq`), the
carrier-restricted coefficient pairing `tensorCoeff ≫ fixedRepMap p` equals `q ≫ (N_V C ↪ C^V)`.

Stated over abstract pairings typed at `homRep` so that every step is a plain `rw` at the
standard transparency: `groupCohomology.evalPairing M C` is typed at `(ihom M).obj C ⊗ M ⟶ C`,
which is `homRep M C ⊗ M ⟶ C` only after unfolding Mathlib's `CategoryTheory.ihom`, so the
`evalPairing` instance of this identity is ill-typed at `.implicit` and no `rw` fires on it. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient identification)
theorem layerEvalPairing_bridge_of_pairing [Module.Finite ℤ M] [Module.Free ℤ M]
    (p : homRep M C ⊗ M ⟶ C)
    (hp : ∀ (f : ↑(homRep M C)) (m : ↑M), p.hom (f ⊗ₜ m) = homApply M C f m)
    (q : homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V) ⊗
        Rep.quotientToInvariants M V.toSubgroup ⟶ layerUniversalNormsRep C V)
    (hq : ∀ f x, q.hom (f ⊗ₜ x) = layerHomApplyMV M C V f x) :
    MonoidalCategory.tensorHom (layerHomFixedRepIso M C V hVfix).hom
          (𝟙 (Rep.quotientToInvariants M V.toSubgroup)) ≫
        MonoidalCategory.tensorHom (layerUniversalNormsSubtype (homRep M C) V)
          (𝟙 (Rep.quotientToInvariants M V.toSubgroup)) ≫
        tensorCoeff (homRep M C) M V.toSubgroup ≫
          fixedRepMap ((homRep M C) ⊗ M) C p V.toSubgroup
      = q ≫ layerUniversalNormsSubtype C V := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro φ x
  apply Subtype.ext
  -- Evaluate both composites (built from `IntertwiningMap.comp`/`.tensor`) at `φ ⊗ₜ x`.
  simp only [Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply]
  rw [Representation.IntertwiningMap.tensor_apply, Representation.IntertwiningMap.tensor_apply,
    ClassFieldTheory.fixedRepMap_val, tensorCoeff_hom_apply_tmul, hp, hq]
  simp only [Rep.hom_id, Representation.IntertwiningMap.id_apply]
  -- Identify the LHS via the value-level compat square `layerHomFixedRepIso_compat_apply`,
  -- then reconcile `layerHomMk M V hVfix (x : ↑M) = x`; both sides are then the value of
  -- `layerHomApplyMV M C V φ x` in `C`.
  rw [layerHomFixedRepIso_compat_apply M C V hVfix φ (x : ↑M)]
  have hmk : layerHomMk M V hVfix (x : ↑M) = x := Subtype.ext (layerHomMk_coe M V hVfix _)
  rw [hmk]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **The layer evaluation-pairing morphism bridge** (bullet 3 of the
`profinite-cup-10-5-3-3-2` route; consumed by the cohomology-level single-term
bridge/assembly `10-5-3-3-2`/`-3`).

For a finitely generated `ℤ`-free discrete `G`-module `M`, a coefficient
`C : Rep ℤ G` and an open normal `V` that fixes `M` (`hVfix`), the coefficient
pairing used by `profiniteLayerCup` — `tensorCoeff ≫ fixedRepMap (evalPairing M C)`
— restricted on its first (internal-Hom) factor along the carrier iso
`layerHomFixedRepIso M C V` followed by the target universal-norms inclusion
`layerUniversalNormsSubtype (homRep M C) V`, equals the block 10-5-2 coefficient
pairing `evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient identification)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading)
-- blueprint.tex cor:profinite-cup-pairing
theorem layerEvalPairing_bridge [Module.Finite ℤ M] [Module.Free ℤ M] :
    MonoidalCategory.tensorHom (layerHomFixedRepIso M C V hVfix).hom
          (𝟙 (Rep.quotientToInvariants M V.toSubgroup)) ≫
        MonoidalCategory.tensorHom (layerUniversalNormsSubtype (homRep M C) V)
          (𝟙 (Rep.quotientToInvariants M V.toSubgroup)) ≫
        tensorCoeff (homRep M C) M V.toSubgroup ≫
          fixedRepMap ((homRep M C) ⊗ M) C (groupCohomology.evalPairing M C) V.toSubgroup
      = groupCohomology.evalPairing (Rep.quotientToInvariants M V.toSubgroup)
          (layerUniversalNormsRep C V) ≫
          layerUniversalNormsSubtype C V :=
  -- Instantiate the abstract bridge at the two evaluation pairings; the pure-tensor formulas are
  -- `groupCohomology.evalPairing_hom_tmul` (polymorphic in ring and group: used over `G` and
  -- `G ⧸ V`).
  -- The statement itself crosses Mathlib's `ihom`/`homRep` spelling (see the docstring above).
  layerEvalPairing_bridge_of_pairing M C V hVfix (groupCohomology.evalPairing M C)
    (fun f m => groupCohomology.evalPairing_hom_tmul M C f m) _
    (fun f x => groupCohomology.evalPairing_hom_tmul _ _ f x)

omit [TotallyDisconnectedSpace G] in
/-- **The single-term layer evaluation-cup bridge** (`profinite-cup-10-5-3-3-2`,
cohomology level). For a finitely generated `ℤ`-free discrete `G`-module `M`, a
coefficient `C` and an open normal `V` fixing `M` (`hVfix`), the finite-layer
cup `profiniteLayerCup (homRep M C) M C (evalPairing M C) i m … V` — after
restricting its first (internal-Hom) factor along the carrier bridge
`jHom = layerHomFixedRepIso M C V ≫ layerUniversalNormsSubtype (homRep M C) V`
(`profinite-cup-10-5-3-3-1`) on Tate cohomology — equals the block 10-5-2
finite Tate cup over `G ⧸ V` with first carrier `homRep (M^V) (N_V C)`, second
factor `M^V`, target `C^V`, and coefficient pairing
`evalPairing (M^V) (N_V C) ≫ (N_V C ↪ C^V)`, up to the same
`tateCohomologyIsoGroupCohomology`/degree `eqToHom` folds that `profiniteLayerCup`
carries on its positive second factor and target.

This is the morphism-level identity consumed by the assembly
`profinite-cup-10-5-3-3-3`: applied to a universal-norm first input
`x = (tateCohomologyFunctor i).map jHom x'`, it rewrites each `profiniteLayerCup`
evaluation term into the corresponding
`tateCup_layerUniversalNorms_delta_both_eval_pushC` term. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (single-term finite-layer identification)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading)
-- blueprint.tex cor:profinite-cup-pairing
-- Length: necessary -- about 25 tactic lines plus comments: two instantiations of the Tate cup's
-- `functorial` axiom (fold the trailing coefficient map; move the carrier bridge into the first
-- factor, closed by `layerEvalPairing_bridge`), a one-line interchange split, one assembling
-- `rw`. Nothing reusable to extract (`hsplit` is `tensorHom_comp_tensorHom` read backwards); the
-- constructions are the right ones; the strategy is direct.
theorem profiniteLayerCup_evalPairing_bridge [Module.Finite ℤ M] [Module.Free ℤ M]
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map
            ((layerHomFixedRepIso M C V hVfix).hom ≫
              layerUniversalNormsSubtype (homRep M C) V))
          (𝟙 (groupCohomology (Rep.quotientToInvariants M V.toSubgroup) m.toNat)) ≫
        profiniteLayerCup (homRep M C) M C (groupCohomology.evalPairing M C) i m hm hq V
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology
              (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)) i))
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants M V.toSubgroup) m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          groupCohomology.tateCup
              (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))
              (Rep.quotientToInvariants M V.toSubgroup) (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants M V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) i m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C V.toSubgroup) (i + m).toNat).hom := by
  -- Abbreviation for the carrier bridge morphism `jHom`.
  set jHom := (layerHomFixedRepIso M C V hVfix).hom ≫
    layerUniversalNormsSubtype (homRep M C) V with hjHom
  -- Rewrite `profiniteLayerCup` into its finite `tateCup` form over `G ⧸ V`.
  rw [profiniteLayerCup_eq_map (homRep M C) M C (groupCohomology.evalPairing M C) i m hm hq V]
  -- Fold the trailing coefficient map into the `tensorCoeff` cup (functorial,
  -- `fA = fB = 𝟙`, `fC = fixedRepMap (evalPairing M C)`).
  have hfold := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      (𝟙 (Rep.quotientToInvariants (homRep M C) V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
      (fixedRepMap (homRep M C ⊗ M) C (groupCohomology.evalPairing M C) V.toSubgroup)
      (tensorCoeff (homRep M C) M V.toSubgroup)
      (tensorCoeff (homRep M C) M V.toSubgroup ≫
        fixedRepMap (homRep M C ⊗ M) C (groupCohomology.evalPairing M C) V.toSubgroup)
      (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfold
  -- Move the carrier-bridge map into the cup's first factor (functorial,
  -- `fA = jHom`, `fB = 𝟙`, `fC = 𝟙`); the compat square is the pairing bridge.
  have hbridge := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      jHom (𝟙 (Rep.quotientToInvariants M V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants C V.toSubgroup))
      (groupCohomology.evalPairing (Rep.quotientToInvariants M V.toSubgroup)
          (layerUniversalNormsRep C V) ≫
        layerUniversalNormsSubtype C V)
      (tensorCoeff (homRep M C) M V.toSubgroup ≫
        fixedRepMap (homRep M C ⊗ M) C (groupCohomology.evalPairing M C) V.toSubgroup)
      (by
        have h := layerEvalPairing_bridge M C V hVfix
        rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, ← hjHom] at h
        exact h) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hbridge
  -- The generic first-factor/second-factor interchange split.
  have hsplit : ∀ {W : ModuleCat ℤ}
      (g : groupCohomology (Rep.quotientToInvariants M V.toSubgroup) m.toNat ⟶ W),
      MonoidalCategory.tensorHom ((tateCohomologyFunctor i).map jHom) g
        = MonoidalCategory.tensorHom
              (𝟙 (tateCohomology
                (homRep (Rep.quotientToInvariants M V.toSubgroup)
                  (layerUniversalNormsRep C V)) i)) g ≫
            MonoidalCategory.tensorHom
              ((tateCohomologyFunctor i).map jHom) (𝟙 W) := by
    intro W g
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  -- Assemble: fold trailing map, interchange the front two tensors, split, apply
  -- the pairing bridge functorial identity.
  rw [← reassoc_of% hfold, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
    hsplit, Category.assoc, reassoc_of% hbridge]

end ContinuousCohomology
