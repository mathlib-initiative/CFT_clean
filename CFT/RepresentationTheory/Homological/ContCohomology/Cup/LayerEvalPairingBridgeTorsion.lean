/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumnDeltaNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerEvalPairingBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnFiniteLayerBridge


/-!
# Part 10/5/3/3/3/1/2/1: the torsion-end coefficient-cup bridge

This module supplies the **torsion analogue** of the free-side value/coefficient
bridge `layerEvalPairing_bridge` / `profiniteLayerCup_evalPairing_bridge`
(`CFT/ProfiniteCup/LayerEvalPairingBridge.lean`), valid with the kernel-end
`A'' = SA.X₃` only `Module.Finite ℤ` (NOT `Module.Free ℤ`).

## The obstruction it resolves

In the term1 assembly `profinite-cup-10-5-3-3-3-1-2` the `profiniteLayerCup`
first-factor input is fed through the residual carrier bridge

  `residualBridge := (unSurjColumnResidualLayerRepIso …).inv ≫
      (flexibleFamilyResidual …).inclusion V`

which lands in the `profiniteLayerCup` first carrier
`Rep.quotientToInvariants (homRep SA.X₃ C) V`.
Block-10-5-2's `pushC` first term instead reads its first factor through
`cruxHom.τ₁`, landing in `cruxRight.X₁ = homRep (Rep.quotientToInvariants SA.X₃ V) (N_V C)`.
These two carriers are related **only** by the carrier iso
`layerHomFixedRepIso SA.X₃ C V`, which is defined only for `Module.Free ℤ SA.X₃`
and fails for the torsion end.  So `map residualBridge` and `map cruxHom.τ₁`
cannot be identified as morphisms.

## The resolution

We never need `residualBridge = cruxHom.τ₁ ≫ iso` as raw morphisms — only that the
two **cup terms** agree.  The `profiniteLayerCup` pairing `evalPairing SA.X₃ C`
evaluates a hom `SA.X₃ → C` on `x`; the `pushC` pairing
`evalPairing (SA.X₃^V) (N_V C) ≫ ι` evaluates a hom `SA.X₃^V → N_V C` on `x`, then
includes `N_V C ↪ C`.  For a fixed `x ∈ SA.X₃^V` the two agree provided the
**value identity**

  `(residualBridge φ)(x) = ι ((cruxHom.τ₁ φ)(x))`   for all `φ ∈ cruxLeft.X₁`,

which follows from the *specification* of the lift `cruxHom.τ₁`
(`hX2.exact.lift (cruxLeft.f ≫ cruxτ₂)`, unique lift through the mono
`cruxRight.f`) plus the value formulas of `unSurjColumnResidualLayerRepIso`,
`flexibleFamilyResidual.inclusion` and `layerUniversalNormsSubtype`, and needs
**no** freeness on `SA.X₃`.  This is the torsion analogue of the free-side value
square `layerHomFixedRepIso_compat_apply`.

## Reuse

* `residualBridge` ingredients — `unSurjColumnResidualLayerRepIso`,
  `unSurjColumnResidualLayerRepIso_hom_coe`, `flexibleFamilyResidual`,
  `FlexibleFamily.inclusion` (`ClassFieldTheory`).
* `cruxLeft`, `cruxRight`, `cruxHom`, `cruxτ₂`, `crux_tateδ_naturality`
  (`ContinuousCohomology.LayerDualColumnDeltaNaturality`, `-1-1`).
* `homApply`, `layerHomApplyMV` (`ContinuousCohomology.HomLayerFinGen(Rep)`).
* `layerUniversalNormsSubtype` (`ClassFieldTheory`).
* `profiniteLayerCup_evalPairing_bridge` (the free-side companion, `-3-3-2`).

blueprint.tex prop:profinite-cup-compat (ii), prop:profinite-cup-compat-divisible-neg,
cup:delta-both-tate (b), rem:profinite-cup-fingen (freeness on A, A', never A'')
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TateCohomology (homRep)
open ContinuousCohomology (tensorCoeff fixedRepMap)
open ClassFieldTheory

namespace ContinuousCohomology

-- `port-source` pinned `attribute [local instance 100001] Submodule.module` (and `Rep.hV2`, dead
-- since `TechDebt.md` §C17) file-wide; the port standard (rule 1) forbids file-level
-- `attribute [local instance]`, so a named local instance carries the same `Submodule.module`
-- datum (idiom of `CFT/ProfiniteCup/LayerEvalPairingBridgeSwappedAlpha.lean`). It is needed by the
-- `Representation.IntertwiningMap.toLinearMap_injective` step of `layerEvalPairing_bridge_torsion`,
-- whose `Module ℤ` slots on the `quotientToInvariants` carriers would otherwise synthesize
-- `AddCommGroup.toIntModule` instead of `hV2`.
noncomputable local instance (priority := 100001) instSubmoduleModuleLEPBT
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    Module R p :=
  Submodule.module p


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **Value of `MonoidalClosed.pre f` on an internal-hom carrier** (via `homApply`),
a local copy of the `private` value formula in
`LayerDualColumnDeltaNaturality`.  For `f : B ⟶ A` in `Rep ℤ H`, precomposition
`(pre f).app X` acts on `g : Hom(A,X)` by precomposition with `f` on underlying
elements: `(pre f g)(b) = g(f b)`.
blueprint.tex cf:universal-norms-lc (precomposition on the internal hom, value level) -/
private theorem pre_app_homApply {H : Type} [Group H] {A B X : Rep ℤ H} (f : B ⟶ A)
    (g : ↑(homRep A X)) (b : ↑B) :
    homApply B X (((MonoidalClosed.pre f).app X).hom g) b = homApply A X g (f.hom b) := by
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev f X
  have h2 := ConcreteCategory.congr_hom key
    (b ⊗ₜ[ℤ] (show ((Rep.ihom A).obj X).V from g))
  simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h2
  exact h2

variable (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (V : OpenNormalSubgroup G)

/-- **The residual carrier bridge** `residualBridge` fed to the `profiniteLayerCup`
first factor in the term1 consumer (`Compat.lean`,
`cupHat_layer_peel_divisible_neg_strict`): the inverse of the faithful residual
layer iso of the dual-over-`C` column, followed by the layerwise inclusion of the
residual flexible family into `(homRep SA.X₃ C)^V`.  Its codomain is
`Rep.quotientToInvariants (homRep SA.X₃ C) V` — the `profiniteLayerCup` first carrier. -/
-- blueprint.tex cf:tate-les-lc (i) (faithful residual layer iso + inclusion)
@[implicit_reducible]
noncomputable def residualBridge (hSD : groupCohomology.DualLeftExact SA C) :
    (cruxLeft SA C V).X₁ ⟶ Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup :=
  (unSurjColumnResidualLayerRepIso (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
      (groupCohomology.dualSC SA C).g (groupCohomology.dualSC SA C).zero
      (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f) V).inv ≫
    (flexibleFamilyResidual (groupCohomology.dualSC SA C).X₁
      (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
        (groupCohomology.dualSC SA C).zero
        (hSD.exact)
        ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion V

variable {SA C V}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]

/-- **The torsion-end coefficient value identity** (the load-bearing content of
`profinite-cup-10-5-3-3-3-1-2-1`; torsion analogue of
`layerHomFixedRepIso_compat_apply`).  For `φ ∈ cruxLeft.X₁` and `x ∈ SA.X₃^V`, the
residual carrier bridge `residualBridge φ`, evaluated on the underlying element
`x : SA.X₃`, equals the inclusion `N_V C ↪ C^V ↪ C` of the value `(cruxHom.τ₁ φ)(x)`
of the lift `cruxHom.τ₁`.  Requires **no** freeness on the torsion end `SA.X₃`. -/
-- blueprint.tex rem:profinite-cup-fingen (value square, torsion end)
-- blueprint.tex cf:tate-les-lc (i) (residual iso + inclusion value formulas)
-- Length (~65 lines): necessary. The proof chases one element through two different carrier
-- bridges (residual iso + inclusion on the left, `cruxHom.τ₁` lift on the right) and meets them
-- at `SA.X₂` through surjectivity of `SA_V.g`; every `have` is one value formula (`hfwd`, `hkey`,
-- `hc`, `hrhs`, `hlhs`) with no reuse elsewhere, and each already cites the API lemma of its
-- construction. Not circular; nothing general to extract.
theorem residualBridge_apply_eq_tau1
    (hSD : groupCohomology.DualLeftExact SA C)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    (φ : ↑(cruxLeft SA C V).X₁) (x : ↑(Rep.quotientToInvariants SA.X₃ V.toSubgroup)) :
    homApply SA.X₃ C
        (((residualBridge SA C V hSD).hom φ :
          ↑(Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup)).val)
        (x : ↑SA.X₃)
      = (((layerUniversalNormsSubtype C V).hom
            (layerHomApplyMV SA.X₃ C V
              ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ) x)).val : ↑C) := by
  -- Surjectivity of the mapped `g` on `V`-invariants (from `hSA_V`): `x = SA_V.g y`.
  obtain ⟨y, hy⟩ : ∃ y : ↑(Rep.quotientToInvariants SA.X₂ V.toSubgroup),
      (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))).g.hom y = x :=
    (Rep.epi_iff_surjective _).1 hSA_V.epi_g x
  -- Name the forward residual layer iso `I` (of the dual-over-`C` column).
  set I := unSurjColumnResidualLayerRepIso (groupCohomology.dualSC SA C).X₁
      (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).f
      (groupCohomology.dualSC SA C).g (groupCohomology.dualSC SA C).zero
      (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f) V with hI
  -- Forward value formula at `v := I.inv φ`.
  have hfwd := unSurjColumnResidualLayerRepIso_hom_coe (groupCohomology.dualSC SA C).X₁
      (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
      (groupCohomology.dualSC SA C).zero (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f) V (I.inv.hom φ)
  -- `I.hom (I.inv φ) = φ` (iso).
  have hhi : I.hom.hom (I.inv.hom φ) = φ := by
    have h : (I.inv ≫ I.hom).hom φ = φ := by rw [I.inv_hom_id]; rfl
    rw [Rep.hom_comp] at h
    exact h
  rw [hhi] at hfwd
  -- Key value identity: `(cruxLeft.f φ)(·) = ((pre SA.g) (I.inv φ))(·)` on `↑(Hom X₂ C)`.
  have hkey : (((cruxLeft SA C V).f.hom φ).val.val : ↑(homRep SA.X₂ C))
      = ((MonoidalClosed.pre SA.g).app C).hom ((I.inv.hom φ).val.val) := by
    have h2 := congrArg Subtype.val hfwd
    rw [fixedRepMap_val] at h2
    exact h2
  -- Element form of the crux naturality square `comm₁₂` (stated in `pre` form).
  have hc : ((MonoidalClosed.pre (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))).g).app (layerUniversalNormsRep C V)).hom
          ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ)
        = layerHomInv SA.X₂ C V hVfix2 ((cruxLeft SA C V).f.hom φ) := by
    have hc0 : ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁ ≫ (cruxRight SA C V).f).hom φ
        = ((cruxLeft SA C V).f ≫ (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₂).hom φ := by
      rw [(cruxHom hVfix1 hVfix2 hSA_V hdiv).comm₁₂]
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hc0
    rw [show (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₂ = cruxτ₂ hVfix2 from rfl, cruxτ₂] at hc0
    exact hc0.trans (layerHomFixedRepIso_inv_hom_apply SA.X₂ C V hVfix2 _)
  -- RHS reduction: unfold `layerUniversalNormsSubtype`, use surjectivity + `comm₁₂`.
  have hrhs :
      (((layerUniversalNormsSubtype C V).hom
          (layerHomApplyMV SA.X₃ C V
            ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ) x)).val : ↑C)
        = homApply SA.X₂ C (((cruxLeft SA C V).f.hom φ).val.val) (y : ↑SA.X₂) := by
    change ((layerHomApplyMV SA.X₃ C V
        ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ) x).val.val : ↑C) = _
    rw [← hy]
    rw [show layerHomApplyMV SA.X₃ C V ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ)
            ((SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
              (V.toSubgroup : Subgroup G))).g.hom y)
          = layerHomApplyMV SA.X₂ C V
              (((MonoidalClosed.pre (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).g).app (layerUniversalNormsRep C V)).hom
                ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ)) y
          from (pre_app_homApply (X := layerUniversalNormsRep C V)
              (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
                (V.toSubgroup : Subgroup G))).g
              ((cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁.hom φ) y).symm]
    rw [hc, layerHomInv_apply_coe SA.X₂ C V hVfix2 ((cruxLeft SA C V).f.hom φ) y]
  -- LHS reduction: `residualBridge = I.inv ≫ inclusion` (a `Rep.subtype`).
  have hlhs :
      homApply SA.X₃ C
          (((residualBridge SA C V hSD).hom φ :
            ↑(Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup)).val) (x : ↑SA.X₃)
        = homApply SA.X₃ C ((I.inv.hom φ).val.val) (x : ↑SA.X₃) := rfl
  -- Assemble.
  rw [hlhs, hrhs, hkey, pre_app_homApply SA.g ((I.inv.hom φ).val.val) (y : ↑SA.X₂)]
  congr 1
  rw [← hy]
  exact fixedRepMap_val SA.X₂ SA.X₃ SA.g V y

/-- **Value-level compat square for abstract pairings** (the content of
`residualBridge_tensorCoeff_compat`). For any coefficient pairing
`p : homRep SA.X₃ C ⊗ SA.X₃ ⟶ C` acting on pure tensors as evaluation (`hp`) and any pairing
`q : cruxRight.X₁ ⊗ SA.X₃^V ⟶ N_V C` (where `cruxRight.X₁ = homRep (SA.X₃^V) (N_V C)`)
acting as `layerHomApplyMV` (`hq`), the two coefficient pairings pulled back to
`cruxLeft.X₁` along `residualBridge` / `cruxHom.τ₁` agree.

Stated over abstract pairings typed at the carriers the proof's rewrites see (`homRep`, and
`cruxRight.X₁` — the codomain of `cruxHom.τ₁`), so that every step is a plain `rw` at the
standard transparency: `groupCohomology.evalPairing M C` is typed at `(ihom M).obj C ⊗ M ⟶ C`,
which is
`homRep M C ⊗ M ⟶ C` only after unfolding Mathlib's `CategoryTheory.ihom`, and
`cruxRight.X₁` is `homRep (SA.X₃^V) (N_V C)` only after unfolding
`Rep.quotientToInvariantsFunctor` (the free-side twin is
`layerEvalPairing_bridge_of_pairing`). -/
-- blueprint.tex rem:profinite-cup-fingen (value square, torsion end)
theorem residualBridge_tensorCoeff_compat_of_pairing
    (hSD : groupCohomology.DualLeftExact SA C)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    (p : homRep SA.X₃ C ⊗ SA.X₃ ⟶ C)
    (hp : ∀ (f : ↑(homRep SA.X₃ C)) (m : ↑SA.X₃), p.hom (f ⊗ₜ m) = homApply SA.X₃ C f m)
    (q : (cruxRight SA C V).X₁ ⊗ Rep.quotientToInvariants SA.X₃ V.toSubgroup ⟶
        layerUniversalNormsRep C V)
    (hq : ∀ f x, q.hom (f ⊗ₜ x) = layerHomApplyMV SA.X₃ C V f x) :
    MonoidalCategory.tensorHom (residualBridge SA C V hSD)
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
          fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C p V.toSubgroup)
      = MonoidalCategory.tensorHom (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (q ≫ layerUniversalNormsSubtype C V) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro ψ x
  apply Subtype.ext
  simp only [Rep.hom_comp, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply]
  rw [Representation.IntertwiningMap.tensor_apply, Representation.IntertwiningMap.tensor_apply,
    fixedRepMap_val, ContinuousCohomology.tensorCoeff_hom_apply_tmul, hp, hq]
  exact residualBridge_apply_eq_tau1 hVfix1 hVfix2 hSD hSA_V hdiv ψ x

/-- **Value-level compat square of the torsion-end bridge** (step 1 of
`profiniteLayerCup_evalPairing_bridge_torsion`).  The two coefficient pairings, pulled
back to the reduced carrier `cruxLeft.X₁` along `residualBridge` / `cruxHom.τ₁`
respectively, agree as `Rep ℤ (G ⧸ V)`-morphisms.  This is the torsion analogue of the
free-side `layerEvalPairing_bridge`; its proof routes through the value identity
`residualBridge_apply_eq_tau1` (not through a carrier iso). -/
-- blueprint.tex rem:profinite-cup-fingen (value square, torsion end)
theorem residualBridge_tensorCoeff_compat
    (hSD : groupCohomology.DualLeftExact SA C)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C) :
    MonoidalCategory.tensorHom (residualBridge SA C V hSD)
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
          fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C
            (groupCohomology.evalPairing SA.X₃ C) V.toSubgroup)
      = MonoidalCategory.tensorHom (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
            (layerUniversalNormsRep C V) ≫
          layerUniversalNormsSubtype C V) :=
  -- Instantiate the abstract square at the two evaluation pairings; the statement itself
  -- crosses Mathlib's `ihom`/`homRep` spelling (see the docstring above).
  residualBridge_tensorCoeff_compat_of_pairing hVfix1 hVfix2 hSD hSA_V hdiv
    (groupCohomology.evalPairing SA.X₃ C)
      (fun f m => groupCohomology.evalPairing_hom_tmul SA.X₃ C f m) _
    (fun f x => groupCohomology.evalPairing_hom_tmul _ _ f x)

/-- **The torsion-end coefficient-cup bridge** (the deliverable of
`profinite-cup-10-5-3-3-3-1-2-1`; torsion analogue of
`profiniteLayerCup_evalPairing_bridge`, valid with `SA.X₃` only
`Module.Finite ℤ`, NOT `Module.Free ℤ`).

The `profiniteLayerCup` term1 — with its first (internal-Hom) factor fed through
the residual carrier bridge `residualBridge` on Tate cohomology — equals
block-10-5-2's first `tateCup` term (`pushC` first factor), whose first factor is
read through the lift `cruxHom.τ₁` into the carrier
`cruxRight.X₁ = homRep (SA.X₃^V) (N_V C)`, with the same
`tateCohomologyIsoGroupCohomology`/degree `eqToHom` folds the free bridge carries.

The two first-factor maps `residualBridge` and `cruxHom.τ₁` land in DIFFERENT
carriers and are NOT identified as morphisms (the identifying carrier iso needs
freeness on `SA.X₃`); the equality holds because the two cup TERMS agree, which
reduces to the value identity `residualBridge_apply_eq_tau1`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (torsion-end single-term identification)
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- blueprint.tex cup:delta-both-tate (b)
-- blueprint.tex rem:profinite-cup-fingen (first-factor carrier re-reading, torsion end)
-- Length (~80 lines, mostly the restated `hpl` unfolding and the two instantiated `functorial`
-- terms): necessary. The value-level compat square, the only genuinely new step, is extracted as
-- `residualBridge_tensorCoeff_compat` (session port-profinitecup-l28-1, which also removed the
-- declaration's transparency marker). What remains is two instantiations of the Tate cup's
-- `functorial` axiom and the interchange split `hsplit_*`, which is `tensorHom_comp_tensorHom`
-- read backwards on two different first factors; the constructions (`residualBridge`,
-- `cruxHom`) are the right ones and the strategy is direct, not circular.
theorem profiniteLayerCup_evalPairing_bridge_torsion
    (hSD : groupCohomology.DualLeftExact SA C)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C)
    [Module.Finite ℤ SA.X₃]
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map (residualBridge SA C V hSD))
          (𝟙 (groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat)) ≫
        profiniteLayerCup (groupCohomology.dualSC SA C).X₁ SA.X₃ C
          (groupCohomology.evalPairing SA.X₃ C) i m hm hq V
      = MonoidalCategory.tensorHom
            ((tateCohomologyFunctor i).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁)
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          groupCohomology.tateCup (cruxRight SA C V).X₁
              (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
              (Rep.quotientToInvariants C V.toSubgroup)
              (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
                  (layerUniversalNormsRep C V) ≫
                layerUniversalNormsSubtype C V) i m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C V.toSubgroup) (i + m).toNat).hom := by
  -- **Step 1 (value-level compat square)**: `residualBridge_tensorCoeff_compat`.
  have hφ := residualBridge_tensorCoeff_compat hVfix1 hVfix2 hSD hSA_V hdiv
  -- **Step 2 (normalise carrier + unfold).**  `(dualSC SA C).X₁` is definitionally
  -- the internal-hom carrier `homRep SA.X₃ C`; normalise the goal to the latter so
  -- the `residualBridge` codomain carrier matches syntactically, then unfold
  -- `profiniteLayerCup` to its `tensorCoeff ≫ fixedRepMap` coefficient-cup form
  -- (avoiding `profiniteLayerCup_eq_map`, which needs `TotallyDisconnectedSpace G`).
  have hpl : profiniteLayerCup (groupCohomology.dualSC SA C).X₁ SA.X₃ C
        (groupCohomology.evalPairing SA.X₃ C)
        i m hm hq V
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup) i))
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          groupCohomology.tateCup (Rep.quotientToInvariants (homRep SA.X₃ C) V.toSubgroup)
              (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
              (Rep.quotientToInvariants C V.toSubgroup)
              (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
                fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C)
                  V.toSubgroup) i m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C V.toSubgroup) (i + m).toNat).hom := rfl
  -- Fold `residualBridge` into the cup's first factor: the resulting cup over
  -- `cruxLeft.X₁` carries the coefficient pairing `φ` of the compat square.
  have hres := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      (residualBridge SA C V hSD) (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants C V.toSubgroup))
      (MonoidalCategory.tensorHom (residualBridge SA C V hSD)
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
          fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C
            (groupCohomology.evalPairing SA.X₃ C) V.toSubgroup))
      (tensorCoeff (homRep SA.X₃ C) SA.X₃ V.toSubgroup ≫
        fixedRepMap ((homRep SA.X₃ C) ⊗ SA.X₃) C (groupCohomology.evalPairing SA.X₃ C) V.toSubgroup)
      (by rw [Category.comp_id]) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hres
  -- Fold `cruxHom.τ₁` into block-10-5-2's cup: the resulting cup over `cruxLeft.X₁`
  -- carries the coefficient pairing `φ_R` of the compat square.
  have hres_tau := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G ⧸ V.toSubgroup)).functorial
      (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
      (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup))
      (𝟙 (Rep.quotientToInvariants C V.toSubgroup))
      (MonoidalCategory.tensorHom (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
          (𝟙 (Rep.quotientToInvariants SA.X₃ V.toSubgroup)) ≫
        (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
            (layerUniversalNormsRep C V) ≫
          layerUniversalNormsSubtype C V))
      (groupCohomology.evalPairing (Rep.quotientToInvariants SA.X₃ V.toSubgroup)
          (layerUniversalNormsRep C V) ≫
        layerUniversalNormsSubtype C V)
      (by rw [Category.comp_id]) i m
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hres_tau
  -- Generic first-factor/second-factor interchange split (residual side).
  have hsplit_res : ∀ {W : ModuleCat ℤ}
      (g' : groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat ⟶ W),
      MonoidalCategory.tensorHom ((tateCohomologyFunctor i).map
          (residualBridge SA C V hSD)) g'
        = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (cruxLeft SA C V).X₁ i)) g'
          ≫ MonoidalCategory.tensorHom ((tateCohomologyFunctor i).map
              (residualBridge SA C V hSD)) (𝟙 W) := by
    intro W g'
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  -- Generic split (torsion / `cruxHom.τ₁` side).
  have hsplit_tau : ∀ {W : ModuleCat ℤ}
      (g' : groupCohomology (Rep.quotientToInvariants SA.X₃ V.toSubgroup) m.toNat ⟶ W),
      MonoidalCategory.tensorHom ((tateCohomologyFunctor i).map
          (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁) g'
        = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (cruxLeft SA C V).X₁ i)) g'
          ≫ MonoidalCategory.tensorHom ((tateCohomologyFunctor i).map
              (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁) (𝟙 W) := by
    intro W g'
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  -- **Step 3 (assembly).**  Reduce both composites to the common `cruxLeft.X₁` cup
  -- (`φ` on the left, `φ_R` on the right), then close by the compat square `hφ`.
  conv_lhs => rw [hpl, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
    hsplit_res, Category.assoc, reassoc_of% hres]
  conv_rhs => rw [hsplit_tau, Category.assoc, reassoc_of% hres_tau]
  rw [hφ]

end ContinuousCohomology
