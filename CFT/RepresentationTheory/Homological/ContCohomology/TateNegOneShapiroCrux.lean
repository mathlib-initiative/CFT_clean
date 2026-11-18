/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroCoind

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneShapiro

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionRestrictedLift

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeNegOne


/-!
# Degree-`(-1)` evaluation crux for the Tate–Shapiro cycle-level reading

Scratch/crux module (see task `profinite-cohom-18-5-2-1-1-3-1-1-2-1-1-2-2`).
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation
open TateCohomology

namespace ContinuousCohomology

section NegOneCrux

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] [DecidableEq G]
  {H : Subgroup G} (B : Rep k ↥H)

-- Align the `Fintype ↥H`/`DecidableEq ↥H` instances with those baked into `gNegOne`
-- (defined in `CFT/Foundations/CompleteResolutionRestrictedLift.lean`, which installs
-- `Fintype ↥H := Fintype.ofFinite _` and derives `DecidableEq ↥H` from `[DecidableEq G]`
-- via `Subtype.instDecidableEq`).  Keeping the same instances here makes the two
-- occurrences of `dualStandardComplex_xIso k ↥H 0` (one from the caller, one inside
-- `gNegOne`) *syntactically identical*, so `Iso.inv_hom_id`-style cancellation fires
-- without forcing `isDefEq`/`whnf` to unfold `transferOfMulAction`.
-- NB: kept as a named `Fintype ↥H` wrapper rather than the blanket
-- `attribute [local instance] Fintype.ofFinite` (idx-68 form): the blanket form re-routes the
-- section's `[Fintype G]` → `Finite G` → `Finite ↥H` through a proof position, which regresses the
-- `unusedSectionVars` linter on `homologyIsoOp_negOne_hom_eq_standardToRestrictedLift` below.
noncomputable local instance instFintypeSubgroupCrux : Fintype ↥H := Fintype.ofFinite _

/-- The transported comparison map at degree `(-1)`, the composite through the two
degree-`(-1)` evaluation isos.  Mirrors the deg-`0`
`standardHomEval_transported_zero_eq_shEval1Underlying` composite. -/
noncomputable def negOneFwd :
    ModuleCat.of k (Rep.coind H.subtype B : Rep.{u, u, u} k G).V ⟶ ModuleCat.of k B.V :=
  (standardHomEvalNegOneIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv
    ≫ (((resCoindHomIso B).hom
          ≫ (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
              ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
                (standardToRestrictedLift H).op)).f (-1)
        ≫ (standardHomEvalNegOneIso B).hom)

-- Statement-level seam (Mathlib): `negOneFwd` composes `(resCoindHomIso B).hom` (codomain of
-- shape `(ComplexShape.down ℤ).symm`) with the transported lift among `ComplexShape.up ℤ`
-- complexes, well-typed only at `default`; without the flag `ModuleCat.hom_comp` cannot split it.
-- No `CFT.*` definition needs to unfold (as for the degree-`0` analog in
-- `TateCohomologyZeroCoind`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Structural reduction of the degree-`(-1)` evaluation crux.**  Applying the
transported comparison map `negOneFwd B` to a coinduced element `w` reduces
(through the two degree-`(-1)` evaluation isos, the `Res ⊣ Coind` adjunction
inverse `resCoindHomEquiv.symm`, and the definitional identification
`(standardToRestrictedLift H).f (-1) = gNegOne H`) to the value at the unique
degree-`0` point of the transposed Hom-chain of
`gNegOne H ≫ (resCoindHomEquiv ...).symm φ_w`.

This is the exact degree-`(-1)` analog of the opening reduction of the deg-`0`
crux `standardHomEval_transported_zero_eq_shEval1Underlying`
(`CFT/ProfiniteCohomology/TateCohomologyZeroCoind.lean:486`); the remaining
obligation for the full crux is to evaluate the right-hand side (the
`transferOfMulAction H 0` sum over `cosetFiber H 0` collapsing to the coset
concentration matching `shapiroCoeff`).

blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
lemma negOneFwd_apply (w : (Rep.coind H.subtype B : Rep.{u, u, u} k G).V) :
    (ModuleCat.Hom.hom (negOneFwd B)) w
      = (dualHomChainsXEquiv B 0
          (gNegOne H ≫ (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
              ((completeStandardResolution k G).complex.X (-1)) B).symm
            ((dualHomChainsXEquiv (Rep.coind H.subtype B : Rep.{u, u, u} k G) 0).symm
              (Finsupp.single default w)))) default := by
  classical
  rw [negOneFwd]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [standardHomEvalNegOneIso_inv_apply]
  refine (standardHomEvalNegOneIso_hom_apply B _).trans
    (congrArg (fun φ => dualHomChainsXEquiv B 0 φ default) ?_)
  rw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.opFunctor_map_f, Quiver.Hom.unop_op, standardToRestrictedLift_f_negOne]
  rfl

/-- Innermost factor of the degree-`(-1)` crux computed: the inverse degreewise Tate
duality equivalence applied to the singleton `Finsupp.single default w` is the self-duality
`dualStandardComplex_xIso` followed by the inverse finite-free Hom adjunction of the
constant function `fun _ => w`.  (Uses that `Fin 0 -> G` is a subsingleton, so
`Finsupp.single default w` reads as the constant function `w`.)

blueprint.tex foundations:tate-def (Def. 1.11) -- negative bridge generator -/
lemma dualHomChainsXEquiv_symm_single_default {k G : Type u} [CommRing k] [Group G]
    [Fintype G] [DecidableEq G] (M : Rep.{u, u, u} k G) (w : M.V) :
    (dualHomChainsXEquiv M 0).symm (Finsupp.single default w)
      = (dualStandardComplex_xIso k G 0).hom ≫
          (Rep.diagonalHomEquiv k G 0 M).symm (fun _ => w) := by
  rw [dualHomChainsXEquiv_symm_apply]
  congr 2
  funext x
  rw [show x = default from Subsingleton.elim _ _]
  simp

/-- Forward factor of the degree-`(-1)` crux at the unique degree-`0` point: the
forward degreewise Tate duality equivalence, read at `default`, is the finite-free
Hom adjunction `diagonalHomEquiv` of the self-duality precomposite, read at `default`.

blueprint.tex foundations:tate-def (Def. 1.11) -- negative bridge generator -/
lemma dualHomChainsXEquiv_apply_default {k G : Type u} [CommRing k] [Group G]
    [Fintype G] [DecidableEq G] (M : Rep.{u, u, u} k G)
    (F : (dualStandardComplex k G).X 0 ⟶ M) :
    (dualHomChainsXEquiv M 0) F default
      = Rep.diagonalHomEquiv k G 0 M ((dualStandardComplex_xIso k G 0).inv ≫ F) default := by
  simp only [dualHomChainsXEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Finsupp.linearEquivFunOnFinite_symm_apply]

/-- `Fin.partialProd` of the empty tuple `default : Fin 0 → ↥H` is the constant-`1`
tuple `Fin 1 → ↥H`. -/
lemma partialProd_default_eq {G : Type u} [Group G] {H : Subgroup G} :
    Fin.partialProd (default : Fin 0 → ↥H) = (fun _ => (1 : ↥H)) := by
  funext i
  fin_cases i
  simp [Fin.partialProd_zero]

/-- Morphism-level cancellation of the `dualStandardComplex_xIso k ↥H 0` pair sitting in
front of `gNegOne H`.  Proved via `Iso.inv_comp_eq` (rather than `Iso.inv_hom_id_assoc`)
so that the two occurrences of `dualStandardComplex_xIso k ↥H 0` — one from the caller's
`dualHomChainsXEquiv_apply_default`, one baked into `gNegOne` — need not be *syntactically*
the same iso.  The `Fintype ↥H`/`DecidableEq ↥H` instances are aligned with those baked into
`gNegOne` by the `local instance instFintypeSubgroupCrux` above.  The one remaining mismatch is
the `Fintype G` instance of the `G`-side `dualStandardComplex_xIso k G 0`: `gNegOne` is stated
over `[Finite G]` and uses `Fintype.ofFinite G`, this file uses the section's `[Fintype G]`.
The two isos agree only after unfolding the self-duality `Rep.ofMulActionDualIso` (whose data
does not depend on the `Fintype` instance), so instead of a closing `rfl` across that unfolding
the proof rewrites one instance into the other through `Subsingleton (Fintype G)` (`h`). -/
lemma xInv_comp_gNegOne :
    (dualStandardComplex_xIso k ↥H 0).inv ≫ gNegOne H
      = transferOfMulAction H 0
          ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).inv := by
  have h (i j : Fintype G) :
      @dualStandardComplex_xIso k _ G _ i _ 0 = @dualStandardComplex_xIso k _ G _ j _ 0 := by
    obtain rfl := Subsingleton.elim i j
    rfl
  rw [Iso.inv_comp_eq, gNegOne, h (Fintype.ofFinite G) ‹_›]

-- The structural-reduction rewrite chain (`negOneFwd_apply`, the two `dualHomChainsXEquiv`
-- lemmas, `diagonalHomEquiv_apply`) unfolds large `Rep`/`ModuleCat` composites; the former
-- `maxRecDepth 10000` override was dead (the proof elaborates at the default depth, measured
-- 2026-09-30, task port-slab-02-fix-4) and was retired.
-- Performance (`hygiene-heartbeats-20`): measured proof cost ~500 heartbeats, so the
-- former `maxHeartbeats 1000000` override was retired (default budget suffices).
-- Long proof (PORT_STANDARD rule 7, ~65 tactic lines).  Is the length necessary?  Yes: it walks
-- one explicit composite across four different presentations (dual Hom-chains, the diagonal
-- adjunction, `transferOfMulAction`'s coset fibre, the `Res ⊣ Coind` adjunction inverse) at the
-- degree-`(-1)`/degree-`0` shape seam, and every step is a different API.  Is there a general lemma
-- to extract, or a construction to fix?  The extraction has already been done: `negOneFwd_apply`,
-- `xInv_comp_gNegOne`, `dualHomChainsXEquiv_apply_default` and `partialProd_default_eq` are
-- separate lemmas above, and the transfer evaluation is isolated here as `hinner`; what remains is
-- single-use glue whose statements mention only those pieces.  Is the strategy suboptimal or
-- circular?  The term-level `Eq.trans (congrArg …)` / `Eq.trans (map_sum …)` pushes look unusual
-- but are deliberate and documented inline (`rw` re-elaborates the `resCoind.symm` application at
-- `instances` transparency, where the `X (-1) = X 0` identification is invisible); nothing it uses
-- depends on this lemma.
/-- **Explicit evaluation of the degree-`(-1)` crux composite.**  The transported
comparison map `negOneFwd B`, applied to a coinduced element `w : Coind B`, equals the
coset-transfer sum `∑_{c ∈ cosetFiber H 0 (fun _ => 1)} w(c 0)`.

This is the machine-checked *lossy reduction* of the crux: it performs the genuine
`transferOfMulAction H 0` coset-fiber collapse and the evaluation-at-`1` of the
`Res ⊣ Coind` adjunction inverse.  The remaining obligation (deferred to a child task)
is purely to identify this coset-transfer sum with `shapiroCoeff` on norm-kernel cycles.

blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
lemma negOneFwd_apply_eval (w : (Rep.coind H.subtype B : Rep.{u, u, u} k G).V) :
    (ModuleCat.Hom.hom (negOneFwd B)) w
      = ∑ c ∈ cosetFiber H 0 (fun _ => (1 : ↥H)), (w : G → B.V) (c 0) := by
  rw [negOneFwd_apply, dualHomChainsXEquiv_symm_single_default,
    dualHomChainsXEquiv_apply_default,
    TateCohomology.diagonalHomEquiv_apply, partialProd_default_eq]
  -- Cancel the `xIso_H` pair at the *morphism* level (avoids `whnf` on `transferOfMulAction`,
  -- via the machine-checked morphism-identity `xInv_comp_gNegOne`).  The goal is now the
  -- clean coset-transfer computation
  --   `resCoind.symm (resmap (transfer (single (fun _ => 1) 1)))
  --      = ∑_{c ∈ cosetFiber H 0 (fun _ => 1)} w (c 0)`,
  -- with all instances uniform (no `xIso_H` inverse/hom pair left).
  rw [← Category.assoc, xInv_comp_gNegOne]
  -- Split the two composites (`transferOfMulAction ≫ resmap` and `resCoind.symm φ`) via
  -- `Rep.hom_comp`/`IntertwiningMap.comp_apply`, evaluate the transfer on the singleton
  -- (`transferOfMulAction_hom_single`, giving the `cosetFiber` sum) and push both maps
  -- through the sum with `map_sum`.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Evaluate the transfer-then-restrict factor on the singleton, isolated as `hinner`
  -- so the outer `resCoind.symm` motive stays type-correct.
  have hinner : (Rep.Hom.hom (transferOfMulAction H 0
        ≫ (Rep.resFunctor H.subtype).map (dualStandardComplex_xIso k G 0).inv))
        (MonoidAlgebra.single (fun _ => (1 : ↥H)) (1 : k))
      = ∑ c ∈ cosetFiber H 0 (fun _ => (1 : ↥H)),
          (dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single c (1 : k)) := by
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      transferOfMulAction_hom_single, map_sum]
    rfl
  -- Push `hinner` through the outer `resCoind.symm` via `congrArg` (rewriting under it
  -- directly makes `rw` re-elaborate the `resCoind.symm` application at `instances`
  -- transparency, where the `X (-1)` = `X 0` defeq is not visible).
  refine Eq.trans (congrArg (fun x => (Rep.Hom.hom
      ((Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
        ((completeStandardResolution k G).complex.X (-1)) B).symm
        ((dualStandardComplex_xIso k G 0).hom ≫
          (Rep.diagonalHomEquiv k G 0 (Rep.coind H.subtype B)).symm (fun _ => w)))) x) hinner) ?_
  -- Push `resCoind.symm` through the sum as a term (`map_sum`), again avoiding `rw`'s
  -- `instances`-transparency re-elaboration of the `X (-1) = X 0` defeq.
  refine Eq.trans (map_sum _ _ _) ?_
  refine Finset.sum_congr rfl (fun c _ => ?_)
  -- `resCoindHomEquiv.symm` is evaluation-at-`1` of the transposed morphism `φ` (see the
  -- `invFun` field of `Rep.resCoindHomEquiv`: `proj 1 ∘ₗ subtype ∘ₗ φ.hom`).
  have hsymm : ((Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
        ((completeStandardResolution k G).complex.X (-1)) B).symm
        ((dualStandardComplex_xIso k G 0).hom ≫
          (Rep.diagonalHomEquiv k G 0 (Rep.coind H.subtype B)).symm (fun _ => w))).hom
        ((dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single c (1 : k)))
      = ((((dualStandardComplex_xIso k G 0).hom ≫
          (Rep.diagonalHomEquiv k G 0 (Rep.coind H.subtype B)).symm (fun _ => w)).hom
          ((dualStandardComplex_xIso k G 0).inv.hom (MonoidAlgebra.single c (1 : k))) :
            (Rep.coind H.subtype B : Rep.{u, u, u} k G).V) : G → B.V) 1 := rfl
  rw [hsymm, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Cancel the `xIso_G` inv/hom pair (both from the SAME source, no diamond).
  rw [Rep.hom_inv_apply]
  -- Inverse diagonal adjunction at `n = 0` gives the coind action at `c 0`.
  rw [TateCohomology.diagonalHomEquiv_symm_apply]
  -- The coind action evaluated at `1 : G` is `w (c 0)` (via `one_mul`).
  change (((Rep.coind H.subtype B : Rep.{u, u, u} k G).ρ (c 0)) w : G → B.V) 1 = _
  simp [Representation.coind, LinearMap.funLeft]

/-- **Degree-`(-1)` reading of the abstract `homologyIsoOp` at the explicit lift
`standardToRestrictedLift H`.**  The `.hom` of the abstract complete-resolution
homology-transport iso `CompleteResolution.homologyIsoOp` — instantiated at the
coefficient functor `Hom_↥H(-, B)`, the restricted complete resolution
`P = completeStandardResolutionRestricted H` and the standard complete resolution
`Q = completeStandardResolution k ↥H` — equals the `homologyMap` of the explicit
identity-covering comparison lift `standardToRestrictedLift H`, transported through
the contravariant `Hom_↥H(-, B)` functor.

This is the degree-`(-1)` analog of `homologyIsoOp_zero_hom_eq_barCmpLift`
(`CFT/ProfiniteCohomology/TateCohomologyZeroCoind.lean:383`), but pinned to
`standardToRestrictedLift H` rather than `barCmpLift H` — the two agree on homology
by lift-independence (`homologyIsoOp_hom_eq_of_covers`), and `standardToRestrictedLift`
is the lift whose degree-`(-1)` component `gNegOne H` is read off by
`negOneFwd_apply_eval` above.  Direct application of
`CompleteResolution.homologyIsoOp_hom_eq_of_covers` at
`standardToRestrictedLift_covers`.

blueprint.tex foundations:restr-complete (Lemma 1.19) -/
lemma homologyIsoOp_negOne_hom_eq_standardToRestrictedLift :
    (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
        (completeStandardResolutionRestricted (k := k) H)
        (completeStandardResolution k ↥H) (-1)).hom =
      HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
            (standardToRestrictedLift H).op)) (-1) :=
  CompleteResolution.homologyIsoOp_hom_eq_of_covers
    ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted (k := k) H)
    (completeStandardResolution k ↥H) (-1)
    (standardToRestrictedLift H) (standardToRestrictedLift_covers H)

end NegOneCrux

end ContinuousCohomology
