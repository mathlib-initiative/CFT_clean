/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.HomogNormalization


/-!
# Class-level negative-degree Tate cup reconciliation (`q = 0` boundary)

This module carries the class-level `q = 0` negative-degree Tate cup theorems
`tateCup_shiftDown_tateNegClass_q0_explicit` and
`tateδ_shiftDown_tateNegClass_cup_q0`, together with the boundary explicit-cup
formula `tateCup_explicit_pNeg_q0`.  All of them use the blueprint-faithful
`q = 1`/prismQ negative-degree cup representative
`Phi C 1 (tateNegCupCochain … 1 x (Psi …))` (a genuine inhomogeneous cocycle over
an arbitrary `CommRing k`, `prismQ_repr_isCocycle`).

**Removed (unfaithful, task `cup-negcup-repr-integral-discrepancy`).**  An earlier
class-level reconciliation `tateNegCupCochain_q0_class_eq_PhiPsi_q1` claimed that
the *raw-`y` `q = 0`* cup cochain `tateNegCupCochain … 0 x y` and the
`Phi`/`Psi` `q = 1` cochain represent the same `Ĥ¹(G, C)` class.  This is
machine-check FALSE over `k = ℤ`: the raw-`y` `q = 0` object is not a Tate cup
representative (not a genuine cocycle in general, and it represents a different
Tate class than the `q = 1`/prismQ side over `ℤ`).  It (and the upstream
`homogNormalization_cup_comparison` / `homogNormalization_PQ_isCoboundary` in
`CFT/Cup/HomogNormalization.lean` it consumed) were unused leaves and have been
removed; see the diagnosis in `CFT/Cup/HomogNormalization.lean` and
`tasks/sources/PQ-CUP-COMPARISON-DIAGNOSIS.md`.  The live descent path
`tateδ_shiftDown_tateNegClass_cup_q0` was already rewired (redesign-2-1-2) to land
on the faithful `q = 1`/prismQ representative, so nothing downstream depends on the
removed comparison.

This module is placed *above* `groupCohomology.HomogNormalization` (imported after it) so
its statements can mention `tateNegCupCochain` (defined in
`CFT/Cup/TateExplicit.lean`, below `HomogNormalization`).
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / cup:tate-explicit (Prop. 2.14) -/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct CategoryTheory.Limits TateCohomology

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`; Mathlib's root `tateCohomology` and
-- `TateCohomology.δ` (which replace the retired `TateCohomology` aliases) take `[Fintype _]`.
-- A named, private `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`, `CFT/Cup/HomogNormalization.lean`).
noncomputable local instance instFintypeOfFiniteTateNegCupClass (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/- **(REMOVED — unfaithful comparison) `tateNegCupCochain_q0_class_eq_PhiPsi_q1`.**
This theorem asserted that the raw-`y` `q = 0` cup cochain
`tateNegCupCochain A B C φ (m+2) 0 x y` and the `Phi`/`Psi` `q = 1` cup cochain
`Phi C 1 (tateNegCupCochain A B C φ (m+2) 1 x (Psi B (m+3) y))` represent the same
`Ĥ¹(G, C)` class.  It is **machine-check FALSE over `k = ℤ`** (task
`cup-negcup-repr-integral-discrepancy`): the raw-`y` `q = 0` object is the
unfaithful representative (not a genuine inhomogeneous cocycle in general, and it
represents a different Tate class than the `q = 1`/prismQ side over `ℤ`).  It
consumed the removed `homogNormalization_cup_comparison` (see the diagnosis in
`CFT/Cup/HomogNormalization.lean` and `tasks/sources/PQ-CUP-COMPARISON-DIAGNOSIS.md`).
It was itself an unused leaf — the live descent path
`tateδ_shiftDown_tateNegClass_cup_q0` (below) was rewired (redesign-2-1-2) to land
on the faithful `q = 1`/prismQ representative, never the raw-`y` `q = 0` object —
so it is removed rather than restated.
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / cup:tate-explicit (Prop. 2.14) -/

/-- **RHS explicit-cup expansion for the general-`n`, `q = 0` C-slot seam**
(prerequisite `profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-2-3`; consumed by the
assembly `tateδ_shiftDown_tateNegClass_cup_q0`).

General-`n` (`n = m + 2 ≥ 2`) analogue of the proven `n = 1`/`p = -1` sibling
`tateCup_shiftDown_tateNegOneClass_q0_explicit`.  The shifted negative-degree Tate
cup `tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
(Int.negSucc (m+2) + 1) (m+3)` (first slot in Tate degree
`Int.negSucc (m+2) + 1 = Int.negSucc (m+1)`, second slot degree `m+3`, target
degree `1`) applied to `tateNegClass (shiftDown A) (m+1) (negDegSeamPullback …)
⊗ tateCocycleClass B (m+3) y` equals the `Ĥ¹(shiftDown C)` class
(`tateCocycleClass`) of the shifted explicit cup cochain
`tateNegCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
(m+2) 0 (negDegSeamPullback …) y` — the SAME raw-`y`, `q = 0` cochain named by
the snake-crux sibling `tateδ_shiftDown_tateNegClass_cup_q0_snake`.

The route mirrors the `n = 1` sibling but must reconcile the raw-`y`, `q = 0`
cup-cochain convention used by the descent crux with the `Phi/Psi`, `q = 1`
convention produced by the general explicit-cup formula `tateCup_explicit_pNeg`
(instantiated on the shifted data at `n' = m+1`, `q' = 1`, giving
`Phi (shiftDown C) 1 (tateNegCupCochain … (m+2) 1 x' (Psi B (m+3) y))`): the two
`1`-cochains represent the same `Ĥ¹(shiftDown C)` class (homogeneous vs.
inhomogeneous cup comparison, `Phi`/`Psi` being chain-homotopy inverses). `hcc`
is taken as an explicit hypothesis (proof-irrelevant, so it agrees with any other
cocycle proof of the same cochain). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n≥2): RHS cup expansion
theorem tateCup_shiftDown_tateNegClass_q0_explicit (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (hcoc : inhomogeneousCochains.d (shiftDown C) (0 + 1)
        (Phi (shiftDown C) 1
          (tateNegCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
            (m + 2) 1
            (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y))) = 0) :
    tateCocycleClass (shiftDown C) (0 + 1)
        (Phi (shiftDown C) 1
          (tateNegCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
            (m + 2) 1
            (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx :
              (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
            (Psi B (m + 3) y))) hcoc
      = (eqToHom (congrArg (tateCohomology (shiftDown C))
          (show (Int.negSucc (m + 2) + 1) + ((((m + 2) + 1) + 0 : ℕ) : ℤ)
              = ((0 + 1 : ℕ) : ℤ) by push_cast [Int.negSucc_eq]; ring))).hom
        ((tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc (m + 2) + 1)
            ((((m + 2) + 1) + 0 : ℕ) : ℤ)).hom
          (tateNegClass (shiftDown A) (m + 1)
              (TateCohomology.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
              (TateCohomology.negDegSeamPullback_isCocycle
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
            ⊗ₜ[k] tateCocycleClass B (((m + 2) + 1) + 0) y hy)) := by
  classical
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  -- ROUTE (i) (profinite-cup-1-1-1-1-3-2-3-4-1-1-1-1; PP-ROUTE-CANONICAL-DECISION.md,
  -- FACESUM-REFUTATION.md).  The corrected descent lands the class on the
  -- section-FREE canonical cocycle `PP(canon)`, while the blueprint-faithful cup
  -- RHS carries the arbitrary-section `tateNegClass (negDegSeamPullback …)`.  Both
  -- input Tate classes are equal (`tateNegClass_negDegSeamPullbackCanon_eq`, the
  -- landed dimension-shift bridge), so rewrite the RHS input class to the
  -- canonical representative, then apply the general explicit cup formula
  -- `tateCup_explicit_pNeg` on the canonical pullback (`n' = m+1`, `q' = 1`).
  rw [← tateNegClass_negDegSeamPullbackCanon_eq A (m + 1) x hx]
  have key :
      (tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
          (shiftDownPairingLeft A B C φ) (Int.negSucc (m + 2) + 1)
          ((((m + 2) + 1) + 0 : ℕ) : ℤ)).hom
          (tateNegClass (shiftDown A) (m + 1)
              (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx)
              (TateCohomology.negDegSeamPullbackCanon_isCocycle A (m + 1) x hx)
            ⊗ₜ[k] tateCocycleClass B (((m + 2) + 1) + 0) y hy)
        = (eqToHom (congrArg (tateCohomology (shiftDown C))
            (show ((1 : ℕ) : ℤ)
                = (Int.negSucc (m + 2) + 1) + ((((m + 2) + 1) + 0 : ℕ) : ℤ) by
              push_cast [Int.negSucc_eq]; ring))).hom
          (tateCocycleClass (shiftDown C) 1
            (Phi (shiftDown C) 1
              (tateNegCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
                (m + 2) 1
                (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx :
                  (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
                (Psi B (m + 3) y)))
            hcoc) :=
    tateCup_explicit_pNeg (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ) (m + 1)
      (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx)
      (TateCohomology.negDegSeamPullbackCanon_isCocycle A (m + 1) x hx)
      1 y hy
  rw [key, ← ModuleCat.comp_apply, eqToHom_trans]
  simp

/-- **Seam identity, general `n ≥ 2`, target Tate degree 0**
(`tateδ_shiftDown_tateNegClass_cup_q0`, deliverable of
`profinite-cup-1-1-1-1-3-1-3-4-1-2-1-1-2`; feeds `tateCup_explicit_pNeg_q0`).

General-`n` (`n = m + 2 ≥ 2`), `q = 0` C-slot (target Tate degree 0)
dimension-shift seam identity: the exact analogue of `tateδ_shiftDown_tateH0Class_cup`
(the `n = 0`/`q = 1` case) one Tate degree lower and for general `n`.  The source
`Ĥ⁰(C)` class `tateH0ToTateZero C (π (cocyclesMk (Phi C 0 (tateNegCupCochain …
((m+2)+1) 0 x (Psi …))) hcocycle))` is mapped by `tateδ (shiftDownShortComplex C) 0`
to `Ĥ¹(shiftDown C)`, and the result equals the shifted cup
`tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
(Int.negSucc (m+2) + 1) (m+3)` on `tateNegClass (shiftDown A) (m+1)
(negDegSeamPullback …) ⊗ tateCocycleClass B (m+3) y`.

MACHINE-CHECKED REDUCTION.  The snake half (steps 1–2) is discharged here by the
general-`n`, `q = 0` snake crux `tateδ_shiftDown_tateNegClass_cup_q0_snake`
together with the generic degree-`0` connecting-map template `tateδ_tateH0Class`
(the source class is already in the `tateH0ToTateZero (π (cocyclesMk (Phi C 0 …)))`
form the template consumes, so no `H0Iso_inv_eq_π` conversion is needed).  The
two remaining obligations are strictly smaller and independent: the cocycle-ness
`hcoc` of the genuine `Phi`/`Psi` degree-`1` cocycle `PP` (built here via
`tateNegCupCochain_isCocycle` on `Psi B (m+3) y` + `Phi_homogD`), and the RHS
explicit-cup expansion `tateCup_shiftDown_tateNegClass_q0_explicit`
(`profinite-cup-…-1-1-2-3`).  CORRECTED (redesign-2-1-2): the snake image `xB`
descends onto `PP`, NOT the raw-`y` `q = 0` cup cochain (refuted, redesign-2:
`W-form(1_G) = ±3 ≠ 0`, so it is not a cocycle and has no class). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p ≤ -2, boundary i+N=0, n≥2): seam
theorem tateδ_shiftDown_tateNegClass_cup_q0 (A B C : Rep k G) [DecidableEq G]
    (φ : A ⊗ B ⟶ C) (m : ℕ)
    (x : Rep.EquivariantValueFun A (Fin ((m + 2) + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A (m + 2) x)
    (y : (Fin (((m + 2) + 1) + 0) → G) → B)
    (hy : inhomogeneousCochains.d B (((m + 2) + 1) + 0) y = 0)
    (hcocycle : inhomogeneousCochains.d C 0
        (Phi C 0
          (tateNegCupCochain A B C φ ((m + 2) + 1) 0
            (x : (Fin ((m + 2) + 1) → G) → A)
            (Psi B (((m + 2) + 1) + 0) y))) = 0) :
    (TateCohomology.δ (shiftDownShortComplex_shortExact C) 0).hom
        ((tateH0ToTateZero C).hom
          ((groupCohomology.π C 0).hom
            (groupCohomology.cocyclesMk
              (Phi C 0
                (tateNegCupCochain A B C φ ((m + 2) + 1) 0
                  (x : (Fin ((m + 2) + 1) → G) → A)
                  (Psi B (((m + 2) + 1) + 0) y)))
              hcocycle)))
      = (eqToHom (congrArg (tateCohomology (shiftDown C))
          (show (Int.negSucc (m + 2) + 1) + ((((m + 2) + 1) + 0 : ℕ) : ℤ)
              = ((0 + 1 : ℕ) : ℤ) by push_cast [Int.negSucc_eq]; ring))).hom
        ((tateCup (k := k) (G := G) (shiftDown A) B (shiftDown C)
            (shiftDownPairingLeft A B C φ) (Int.negSucc (m + 2) + 1)
            ((((m + 2) + 1) + 0 : ℕ) : ℤ)).hom
          (tateNegClass (shiftDown A) (m + 1)
              (TateCohomology.negDegSeamPullback
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
              (TateCohomology.negDegSeamPullback_isCocycle
                (shiftDownShortComplex_shortExact A) (m + 1) x hx)
            ⊗ₜ[k] tateCocycleClass B (((m + 2) + 1) + 0) y hy)) := by
  classical
  have : NeZero (0 + 1) := by rw [Nat.zero_add]; infer_instance
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  have hS := shiftDownShortComplex_shortExact C
  -- Cocycle-ness of the genuine `Phi`/`Psi` degree-`1` cocycle `PP` (via
  -- `tateNegCupCochain_isCocycle` on `Psi B (m+3) y` + `Phi_homogD`).  This
  -- replaces the FALSE raw-`y` `hcc` (refuted, redesign-2): the raw-`y` `q = 0`
  -- cup cochain is NOT a cocycle, so it can no longer appear on this path.
  have hcoc : inhomogeneousCochains.d (shiftDown C) (0 + 1)
      (Phi (shiftDown C) 1
        (tateNegCupCochain (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
          (m + 2) 1
          (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx :
            (Fin (m + 2) → G) → (shiftDownShortComplex A).X₁)
          (Psi B (m + 3) y))) = 0 := by
    have hh := tateNegCupCochain_isCocycle (shiftDown A) B (shiftDown C)
      (shiftDownPairingLeft A B C φ) (m + 1)
      (TateCohomology.negDegSeamPullbackCanon A (m + 1) x hx)
      (TateCohomology.negDegSeamPullbackCanon_isCocycle A (m + 1) x hx)
      1 (Psi B (m + 3) y) (isHomogeneous_Psi B (m + 3) y) (homogD_Psi_eq_zero B (m + 3) y hy)
    have h := Phi_homogD (shiftDown C) 1 _ hh.1
    rw [hh.2, map_zero] at h
    exact h.symm
  obtain ⟨u, xB, hxBc, hu, hxB, heq⟩ :=
    tateδ_shiftDown_tateNegClass_cup_q0_snake A B C φ m x hx y hy hcoc
  rw [show (TateCohomology.δ hS 0).hom
          ((tateH0ToTateZero C).hom
            ((groupCohomology.π C 0).hom
              (groupCohomology.cocyclesMk
                (Phi C 0
                  (tateNegCupCochain A B C φ ((m + 2) + 1) 0
                    (x : (Fin ((m + 2) + 1) → G) → A)
                    (Psi B (((m + 2) + 1) + 0) y)))
                hcocycle)))
        = tateCocycleClass (shiftDown C) (0 + 1) xB hxBc
      from tateδ_tateH0Class hS _ _ u hu xB hxB hxBc,
    heq]
  exact tateCup_shiftDown_tateNegClass_q0_explicit A B C φ m x hx y hy hcoc

/- **Relocated (`tateCup_explicit_pNeg_q0`).**  The explicit Tate cup formula,
`p ≤ -2` branch, `q = 0` (target Tate degree 0) boundary (blueprint
`cup:tate-explicit`, Prop. 2.14) has been moved *upstream* into
`CFT/Cup/TateExplicit.lean` (child
`profinite-cup-base-bridge-refute-1-2-1-1-2-1-1-1-3-1-1-2-1`) so the base-case
helper `seamDescentSourceCup_explicit` can cite it without an import inversion.
It is re-exported here via the import chain (`HomogNormalization` → `TateExplicit`);
its proof remains deferred to `profinite-cup-1-1-1-1-3-1-3-4-1-2-1`. -/

end groupCohomology
