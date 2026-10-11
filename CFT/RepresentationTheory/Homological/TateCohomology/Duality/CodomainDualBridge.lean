/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TorsionCharacterPontryaginBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginColimitLimitGeneral


/-!
# Codomain bridge: `ℚ/ℤ`-dual ↔ Pontryagin dual of the discrete-torsion `A`-side

For the `i ≤ 0` regime of `cf:nakayama-tate-profinite` (`dual:abstract`(i),
`ℤ`-free branch), the two sides of the `dual-4-3-1` identification carry
*syntactically different* dual codomains:

* the topological-dual codomain of `thetaLeZeroCts`
  (`CFT/Duality/TopologicalDual.lean`):
  `TateDisc A (2-i) →ₜ+ QModZd`  — continuous `ℚ/ℤ`-characters of the discrete
  `A`-side `Ĥ²⁻ⁱ(G,A)`;
* the Pontryagin-dual codomain of `nakayamaTateProfiniteNonpos`
  (`CFT/ClassFormations/Reciprocity.lean`):
  `Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2-i))))`.

Because the `A`-side `Ĥ²⁻ⁱ(G,A)` (`2 - i ≥ 2 ≥ 1`) is **discrete torsion**
(`isTorsion_tateProfinite`), every algebraic `ℚ/ℤ`-character is automatically
continuous and lands in the torsion subgroup `ℚ/ℤ ⊂ Circle`, so the two duals
coincide.  This module produces the reconciling `AddEquiv`
(`codomainDualBridge`), evaluation-compatible: a character
`χ : TateDisc A (2-i) →ₜ+ QModZd` and its image agree, through the
`ℚ/ℤ ↪ Circle` embedding `qCircleHom`, on every element.

## Structure of the bridge

`codomainDualBridge = ctsHomCharacterEquiv ≫ torsionCharacterPontryaginAddEquiv`:

1. `ctsHomCharacterEquiv` : `(TateDisc A j →ₜ+ QModZd) ≃+ CharacterModule ↥(tateProfinite A j)`
   — repackage a continuous `ℚ/ℤ`-character of the discrete `TateDisc A j`
   (`= ↥(tateProfinite A j)` with the discrete topology) as an *algebraic*
   character module element (continuity is automatic and forgotten; the
   incarnation identity `TateDisc.equiv` transports the domain).
2. `ClassFieldTheory.torsionCharacterPontryaginAddEquiv`
   (`TorsionCharacterPontryaginBridge.lean`) — the discrete-torsion
   reconciliation `CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M))`,
   applied with `M = ↥(tateProfinite A (2-i))` under the module-side topology
   `aSideTopology A (2-i)` (discrete, `discreteTopology_aSide`), matching the
   instance used inside `nakayamaTateProfiniteNonpos`.

## Reuse

* `TateDisc`, `QModZd`, `→ₜ+` : `CFT/Duality/TopologicalDual.lean`.
* `torsionCharacterPontryaginAddEquiv` :
  `CFT/ClassFormations/TorsionCharacterPontryaginBridge.lean`.
* `aSideTopology`, `discreteTopology_aSide` :
  `CFT/ClassFormations/{NakayamaTateProfiniteTarget,PontryaginColimitLimitGeneral}.lean`.
* `isTorsion_tateProfinite` : `CFT/ProfiniteCohomology/Tate.lean`.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Continuous `ℚ/ℤ`-character ↔ algebraic character module** for a
positive-degree (discrete) `A`-side Tate group.  Since `TateDisc A j`
(`= ↥(tateProfinite A j)` with the discrete topology) is discrete and `QModZd`
(`= ℚ/ℤ`) is discrete, continuity is automatic, so a continuous character
`TateDisc A j →ₜ+ QModZd` is the same data as an algebraic character module
element `CharacterModule ↥(tateProfinite A j) = ↥(tateProfinite A j) →+ ℚ/ℤ`.  The
transport across the `TateDisc.equiv` incarnation identity keeps the underlying
character unchanged. -/
-- blueprint.tex profinite-cohom:topology (i) (continuous = algebraic ℚ/ℤ-dual, discrete A-side)
noncomputable def ctsHomCharacterEquiv (A : Rep ℤ G) (j : ℤ) :
    (TateDisc A j →ₜ+ QModZd) ≃+ CharacterModule ↥(tateProfinite A j) where
  toFun φ :=
    (QModZd.equiv.toAddMonoidHom.comp φ.toAddMonoidHom).comp
      (TateDisc.equiv A j).symm.toAddMonoidHom
  invFun c :=
    ⟨QModZd.ofHom ((c : ↥(tateProfinite A j) →+ QModZ).comp
        (TateDisc.equiv A j).toAddMonoidHom), continuous_of_discreteTopology⟩
  left_inv φ := by
    apply ContinuousAddMonoidHom.ext
    intro x
    rfl
  right_inv c := by
    ext x
    rfl
  map_add' φ ψ := by
    ext x
    rfl

omit [TotallyDisconnectedSpace G] in
@[simp] theorem ctsHomCharacterEquiv_apply (A : Rep ℤ G) (j : ℤ)
    (φ : TateDisc A j →ₜ+ QModZd) (x : ↥(tateProfinite A j)) :
    ctsHomCharacterEquiv A j φ x
      = QModZd.equiv (φ ((TateDisc.equiv A j).symm x)) :=
  rfl

omit [TotallyDisconnectedSpace G] in
@[simp] theorem ctsHomCharacterEquiv_symm_apply (A : Rep ℤ G) (j : ℤ)
    (c : CharacterModule ↥(tateProfinite A j)) (x : TateDisc A j) :
    (ctsHomCharacterEquiv A j).symm c x = QModZd.equiv.symm (c (TateDisc.equiv A j x)) :=
  rfl

/-- **Codomain bridge (`dual-4-3-1-1`).**  For `A : Rep ℤ G` finitely generated
and discrete, and `i ≤ 0` (so `2 - i ≥ 2 ≥ 1`, the `A`-side `Ĥ²⁻ⁱ(G,A)` discrete
torsion), the topological-dual codomain of `thetaLeZeroCts` is `AddEquiv` to the
Pontryagin-dual codomain of `nakayamaTateProfiniteNonpos`:
```
  (TateDisc A (2-i) →ₜ+ QModZd)
    ≃+ Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2-i)))).
```
The Pontryagin dual is taken for the module-side topology `aSideTopology A (2-i)`
(discrete), exactly the instance used inside `nakayamaTateProfiniteNonpos`.  The
bridge is evaluation-compatible: a character `χ` and its image agree, through the
`ℚ/ℤ ↪ Circle` embedding, on every element (see
`codomainDualBridge_apply_toMul`). -/
-- blueprint.tex cf:nakayama-tate-profinite (codomain ℚ/ℤ-dual ↔ Pontryagin-dual, i ≤ 0)
noncomputable def codomainDualBridge (A : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (i : ℤ) (hi : i ≤ 0) :
    letI := aSideTopology A (2 - i)
    (TateDisc A (2 - i) →ₜ+ QModZd)
      ≃+ Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i)))) :=
  letI := aSideTopology A (2 - i)
  haveI : DiscreteTopology ↥(tateProfinite A (2 - i)) :=
    discreteTopology_aSide A (2 - i) (by omega)
  (ctsHomCharacterEquiv A (2 - i)).trans
    (torsionCharacterPontryaginAddEquiv ↥(tateProfinite A (2 - i))
      (isTorsion_tateProfinite hA (by omega)))

omit [TotallyDisconnectedSpace G] in
/-- **Evaluation-compatibility of the codomain bridge.**  The image of a character
`χ : TateDisc A (2-i) →ₜ+ QModZd` under `codomainDualBridge`, evaluated (as a
`Circle`-valued Pontryagin character) at `x : ↥(tateProfinite A (2-i))`, is the
image of `χ x` under the `ℚ/ℤ ↪ Circle` embedding `qCircleHom` — i.e. the
underlying character is unchanged, only the coefficient packaging differs. -/
-- blueprint.tex cf:nakayama-tate-profinite (codomain bridge evaluation-compatible)
@[simp] theorem codomainDualBridge_apply_toMul (A : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (i : ℤ) (hi : i ≤ 0)
    (χ : TateDisc A (2 - i) →ₜ+ QModZd) (x : ↥(tateProfinite A (2 - i))) :
    letI := aSideTopology A (2 - i)
    Additive.toMul (codomainDualBridge A hA i hi χ) (Multiplicative.ofAdd x)
      = qCircleHom (Multiplicative.ofAdd
          (QModZd.equiv (χ ((TateDisc.equiv A (2 - i)).symm x)))) := by
  let := aSideTopology A (2 - i)
  have : DiscreteTopology ↥(tateProfinite A (2 - i)) :=
    discreteTopology_aSide A (2 - i) (by omega)
  rfl

end TateCohomology
