/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateAssocSlotA

/-!
# Associativity of the Tate cup product: the slot-`C` dimension-shift steps

The third-slot (rightmost) analogues of the slot-`A`/slot-`B` associativity steps: the
`E`-transport helpers moving `𝟙 ⊗ₘ (𝟙 ⊗ₘ tateδ)` through both sides of
`IsTateCupAssoc A B C p q r` for the shift-up and shift-down short exact sequences of `C`
(with their seam-typed twins over `tateShiftDownδ`/`tateDegCast`), the induction steps
built from them, the evaluation-pairing specialization of the two-sided
`δ`-compatibility (`tateCup_delta_both_eval`, blueprint `cup:delta-both-tate`(b)), and
the first-slot shift-up transport `tateCup_shiftUp_delta_left`.

blueprint.tex cup:tate (Prop. 2.13), cup:delta-both-tate (Prop. 2.20).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (port-cup-l15-1): Mathlib's `tateCohomology` (which replaced the retired
-- `CFT.Foundations.tateCohomology`, RETIREMENT_MAP §C4) takes `[Fintype G]`; the enumeration
-- is supplied by a named `local instance` (the sibling idiom of `CFT/Cup/TateAssocSlotA.lean`),
-- `local` so it does not leak downstream.
noncomputable local instance fintypeOfFiniteTateAssocShiftRight : Fintype G := Fintype.ofFinite G

section ShiftRightUpRHSHelper
-- The `.X₁`/`.X₃` ↔ `C`/`shiftUp C` junction defeqs in the associator-naturality
-- transport are only `instances`-transparent; make `shiftUp`/`shiftUpShortComplex`
-- locally reducible so the `rw` chain (mirroring `ShiftMidUpRHSHelper`) type-checks.
-- The statement's `eqToHom` degree bridges are written via `congrArg` so they stay
-- transparency-robust under this local reducibility.

-- Budget: the section-wide `attribute [local reducible] shiftUp` hack (ELABORATION.md
-- technique 2) collapses the `.X₁/.X₃` junctions but multiplies `whnf` cost over the
-- nested cup folds; 800000 is the least `2^k·200000` budget that suffices with the hack
-- retained (allowed for shiftUp; measured, elab-api-m5-1).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS `E`-transport helper for the slot-`C` upward associativity step**
(`cup-12-5-4-1-4`). Computes `E ≫ RHS` where `RHS` is the right-hand side of
`IsTateCupAssoc A B C p q (r+1)` (per `isTateCupAssoc_iff`) and
`E := 𝟙_{Ĥ^p A ⊗ Ĥ^q B} ⊗ₘ tateδ (shiftUpShortComplex_shortExact C) r`, folding it
into the slot-`C` `shiftUp` normal form shared with the LHS helper
(`isTateCupAssoc_shift_right_up_lhs`, `cup-12-5-4-1-3`).  It is the third-slot
analogue of `isTateCupAssoc_shift_mid_up_rhs` (`cup-12-5-3-1-3`); the two right-slot
connecting transports (inner `B ⌣ C` and outer `A ⌣ (B ⊗ C)`) emit signs
`(-1)^{q.natAbs}` and `(-1)^{p.natAbs}` (same parity as the LHS helper's
`(-1)^{(p+q).natAbs}`), and the α.inv bridge reconciles the two target SESes via
`Foundations.tateδ_shiftUpShortComplex_naturality` and `shiftUpPairingRight_assoc`.

Proof deferred to `cup-12-5-4-1-4-1`: the term-mode transport chain of the recipe
(associator naturality of `E`, `tateδ_tateCup_shiftUp_right B C q r` on the inner
cup, `tateδ_tateCup_shiftUp_right A (B⊗C) p (q+r)` on the outer cup, then the
whnf-safe SES bridge across `(α_ A B C).inv`). No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (up), RHS transport
theorem isTateCupAssoc_shift_right_up_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C) r) ≫
      ((α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology C (r + 1))).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q (r + 1)) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + (r + 1)) ≫
        (tateCohomologyFunctor (p + (q + (r + 1)))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (p + (q + (r + 1)) : ℤ) = (p + q) + (r + 1) by ring])) =
      ((-1 : k) ^ q.natAbs) •
        (((-1 : k) ^ p.natAbs) •
          ((α_ (tateCohomology A p)
                (tateCohomology B q)
                (tateCohomology (shiftUp C) r)).hom ≫
            tensorHom (𝟙 (tateCohomology A p))
              (tateCup B (shiftUp C) (shiftUp (B ⊗ C))
                (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
            tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
              (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
            TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
            eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + (q + (r + 1)) by ring]; rfl) ≫
            (tateCohomologyFunctor (p + (q + (r + 1)))).map (α_ A B C).inv ≫
            eqToHom (by rw [show (p + (q + (r + 1)) : ℤ) = (p + q) + (r + 1) by ring]))) := by
  -- Mirror the term-mode transport chain of `isTateCupAssoc_shift_mid_up_rhs`
  -- (`cup-12-5-3-1-3`), specialised to the slot-`C` (rightmost) shift: both cups now
  -- emit right-slot connecting maps (`tateCup_shiftUp_delta_right`), so the inner
  -- `B ⌣ C` fold carries a `(-1)^{q}` and the outer `A ⌣ (B⊗C)` fold a `(-1)^{p}`.
  -- Rewrite `𝟙_{Ĥ^p A ⊗ Ĥ^q B}` as `𝟙 ⊗ₘ 𝟙` so `E = (𝟙 ⊗ₘ 𝟙) ⊗ₘ δC` is in the
  -- `(f ⊗ₘ g) ⊗ₘ h` shape required by `associator_naturality`.
  -- `tateCup_shiftUp_delta_right` is defined later in this file, so inline its
  -- `IsTateCup.delta_right` instantiation for the inner (`B ⌣ C`) and outer
  -- (`A ⌣ (B⊗C)`) canonical cups (both emit a `(-1)^{·}` right-slot sign).
  have hInner :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology B q))
            (TateCohomology.δ (shiftUpShortComplex_shortExact C) r) ≫
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q (r + 1) =
        ((-1 : k) ^ q.natAbs) •
          (tateCup B (shiftUp C) (shiftUp (B ⊗ C))
              (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r ≫
            TateCohomology.δ (shiftUpShortComplex_shortExact (B ⊗ C)) (q + r) ≫
            eqToHom (by
              change tateCohomology (B ⊗ C) ((q + r) + 1)
                = tateCohomology (B ⊗ C) (q + (r + 1))
              rw [show ((q + r) + 1 : ℤ) = q + (r + 1) by ring])) :=
    ((tateCup_isTateCup (k := k) (G := G)).delta_right B
        (shiftUpShortComplex_shortExact C) (shiftUpShortComplex_shortExact (B ⊗ C))
        (indPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) (𝟙 (B ⊗ C))
        (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C)))
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          shiftUp_ladder_right_f B C (B ⊗ C) (𝟙 (B ⊗ C)))
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          (shiftUp_ladder_right_g B C (B ⊗ C) (𝟙 (B ⊗ C))).symm) q r).symm
  have hOuter :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (TateCohomology.δ (shiftUpShortComplex_shortExact (B ⊗ C)) (q + r)) ≫
          tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p ((q + r) + 1) =
        ((-1 : k) ^ p.natAbs) •
          (tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
              (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
            TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
            eqToHom (by
              change tateCohomology (A ⊗ (B ⊗ C)) ((p + (q + r)) + 1)
                = tateCohomology (A ⊗ (B ⊗ C)) (p + ((q + r) + 1))
              rw [show ((p + (q + r)) + 1 : ℤ) = p + ((q + r) + 1) by ring])) :=
    ((tateCup_isTateCup (k := k) (G := G)).delta_right A
        (shiftUpShortComplex_shortExact (B ⊗ C))
        (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C)))
        (indPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) (𝟙 (A ⊗ (B ⊗ C)))
        (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))))
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          shiftUp_ladder_right_f A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))))
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          (shiftUp_ladder_right_g A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))).symm) p (q + r)).symm
  -- Associator naturality, stated over the junction objects (`tateCohomology C (r + 1)` /
  -- `tateCohomology (shiftUp C) r`) so that the `rw` below matches syntactically.
  have hnat :
      ((𝟙 (tateCohomology A p) ⊗ₘ 𝟙 (tateCohomology B q)) ⊗ₘ
          TateCohomology.δ (shiftUpShortComplex_shortExact C) r) ≫
        (α_ (tateCohomology A p) (tateCohomology B q) (tateCohomology C (r + 1))).hom =
      (α_ (tateCohomology A p) (tateCohomology B q) (tateCohomology (shiftUp C) r)).hom ≫
        (𝟙 (tateCohomology A p) ⊗ₘ
          (𝟙 (tateCohomology B q) ⊗ₘ TateCohomology.δ (shiftUpShortComplex_shortExact C) r)) :=
    MonoidalCategory.associator_naturality _ _ _
  rw [← MonoidalCategory.id_tensorHom_id (tateCohomology A p)
      (tateCohomology B q)]
  rw [← Category.assoc, hnat, Category.assoc]
  rw [← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        (𝟙 (tateCohomology B q) ⊗ₘ
          TateCohomology.δ (shiftUpShortComplex_shortExact C) r))
      (𝟙 (tateCohomology A p) ⊗ₘ tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q (r + 1)),
    tensorHom_comp_tensorHom, Category.id_comp, hInner]
  rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, whiskerLeft_comp,
    ← id_tensorHom, ← id_tensorHom, ← id_tensorHom]
  have hbr : ∀ (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology (A ⊗ (B ⊗ C)) (p + n) ⟶ W),
      (𝟙 (tateCohomology A p) ⊗ₘ
          eqToHom (congrArg (tateCohomology (B ⊗ C)) e)) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p n ≫ w =
      tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p m ≫
        eqToHom (congrArg (tateCohomology (A ⊗ (B ⊗ C))) (by rw [e])) ≫ w := by
    intro m n e W w; subst e; simp
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [hbr ((q + r) + 1) (q + (r + 1)) (by ring),
    ← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        TateCohomology.δ (shiftUpShortComplex_shortExact (B ⊗ C)) (q + r))
      (tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p ((q + r) + 1)),
    hOuter]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
    eqToHom_trans_assoc]

end ShiftRightUpRHSHelper

section ShiftRightUpCoreHelper
-- The `.X₁`/`.X₃` ↔ `C`/`shiftUp C` junction defeqs used in the naturality
-- bridge are only `instances`-transparent; make `shiftUp`/`shiftUpShortComplex`
-- locally reducible (mirroring `ShiftRightUpRHSHelper`) so the transport chain of
-- the core equation type-checks.

-- Budget: the section-wide `attribute [local reducible] shiftUp` hack (ELABORATION.md
-- technique 2) collapses the `.X₁/.X₃` junctions but multiplies `whnf` cost over the
-- nested cup folds; 800000 is the least `2^k·200000` budget that suffices with the hack
-- retained (allowed for shiftUp; measured, elab-api-m5-1).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS naturality bridge for the slot-`C` upward combine core**
(`cup-12-5-4-1-5-1-1-1`). Rewrites the right-bracketed form `R₀ ≫ Θ` — the RHS
`R₀` of `ih A B (shiftUp C)` (base bidegree `(p, q, r)` for the shifted third
module, see `isTateCupAssoc_iff`) postcomposed by the common LHS-tail transport
`Θ = map (shiftUpPairingRight (A⊗B) C ((A⊗B)⊗C) 𝟙) ≫ tateδ (shiftUpSES ((A⊗B)⊗C))
((p+q)+r) ≫ eqToHom` — into the fully `shiftUp`-transported right bracketing `S_R`
of `isTateCupAssoc_shift_right_up_core`.

Proof route (task `cup-12-5-4-1-5-1-1`, step 2): the inner canonical cup
`tateCup B (shiftUp C) (B⊗shiftUp C) 𝟙` bridges to the folded
`tateCup B (shiftUp C) (shiftUp (B⊗C)) (shiftUpPairingRight B C (B⊗C) 𝟙)` via
`(tateCup_isTateCup).functorial`; the outer cup + `(α_ A B (shiftUp C)).inv`
tail is reconciled with `(α_ A B C).inv` via `shiftUpPairingRight_assoc` and
`Foundations.tateδ_shiftUpShortComplex_naturality` across the associator, plus
`eqToHom`/`eqToHom_trans` degree bookkeeping. No added hypotheses. Proof deferred
to `cup-12-5-4-1-5-1-1-1`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (up), RHS bridge
theorem isTateCupAssoc_shift_right_up_core_rhs (p q r : ℤ) (A B C : Rep k G) :
    (((α_ (tateCohomology A p)
            (tateCohomology B q)
            (tateCohomology (CFT.Foundations.shiftUp C) r)).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (CFT.Foundations.shiftUp C)
            (B ⊗ CFT.Foundations.shiftUp C : Rep k G)
            (𝟙 (B ⊗ CFT.Foundations.shiftUp C : Rep k G)) q r) ≫
        tateCup A (B ⊗ CFT.Foundations.shiftUp C : Rep k G)
          (A ⊗ (B ⊗ CFT.Foundations.shiftUp C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ CFT.Foundations.shiftUp C) : Rep k G)) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (α_ A B (CFT.Foundations.shiftUp C)).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])) ≫
      ((tateCohomologyFunctor ((p + q) + r)).map
          (shiftUpPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
        TateCohomology.δ
          (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) ((p + q) + r) ≫
        eqToHom (show
            tateCohomology ((A ⊗ B) ⊗ C : Rep k G) (((p + q) + r) + 1)
              = tateCohomology ((A ⊗ B) ⊗ C : Rep k G) ((p + q) + (r + 1)) by
          rw [show (((p + q) + r) + 1 : ℤ) = (p + q) + (r + 1) by ring])))
      = ((α_ (tateCohomology A p)
              (tateCohomology B q)
              (tateCohomology (shiftUp C) r)).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup B (shiftUp C) (shiftUp (B ⊗ C))
              (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
          tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
          eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + (q + (r + 1)) by ring]; rfl) ≫
          (tateCohomologyFunctor (p + (q + (r + 1)))).map (α_ A B C).inv ≫
          eqToHom (by rw [show (p + (q + (r + 1)) : ℤ) = (p + q) + (r + 1) by ring])) := by
  -- STEP 1 (machine-checked functorial folds — the structural half of the bridge).
  -- Inner-cup fold: the canonical `𝟙`-pairing cup `B ⌣ shiftUp C` into `B ⊗ shiftUp C`
  -- bridges to the `shiftUpPairingRight`-pairing cup into `shiftUp (B ⊗ C)` via
  -- `(tateCup_isTateCup).functorial` (fA = 𝟙 B, fB = 𝟙 (shiftUp C),
  -- fC = shiftUpPairingRight B C (B⊗C) 𝟙).
  have hInnerFold :
      tateCup B (shiftUp C) (shiftUp (B ⊗ C))
          (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r
        = tateCup B (shiftUp C) (B ⊗ shiftUp C : Rep k G)
            (𝟙 (B ⊗ shiftUp C : Rep k G)) q r ≫
          (tateCohomologyFunctor (q + r)).map
            (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) := by
    have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 B)
      (𝟙 (shiftUp C)) (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C)))
      (𝟙 (B ⊗ shiftUp C : Rep k G))
      (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C)))
      (by rw [MonoidalCategory.id_tensorHom_id]) q r
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id,
      Category.id_comp] at h
    exact h
  -- Outer-cup fold: `A ⌣ (B ⊗ shiftUp C)` (canonical `𝟙` pairing) bridges to
  -- `A ⌣ shiftUp (B ⊗ C)` (shiftUpPairingRight) via `functorial` along
  -- fB = shiftUpPairingRight B C (B⊗C) 𝟙, the transport morphism being
  -- fC_out = (A ◁ shiftUpPairingRight B C (B⊗C) 𝟙) ≫ shiftUpPairingRight A (B⊗C) (A⊗(B⊗C)) 𝟙.
  have hOuterFold :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          ((tateCohomologyFunctor (q + r)).map
            (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C)))) ≫
        tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
          (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r)
      = tateCup A (B ⊗ shiftUp C : Rep k G) (A ⊗ (B ⊗ shiftUp C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ shiftUp C) : Rep k G)) p (q + r) ≫
          (tateCohomologyFunctor (p + (q + r))).map
            ((A ◁ shiftUpPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
              shiftUpPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
                (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
    have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 A)
      (shiftUpPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
      ((A ◁ shiftUpPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
        shiftUpPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
      (𝟙 (A ⊗ (B ⊗ shiftUp C) : Rep k G))
      (shiftUpPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
      (by rw [MonoidalCategory.id_tensorHom, Category.id_comp]) p (q + r)
    simp only [CategoryTheory.Functor.map_id] at h
    exact h
  -- Combine the two folds: rewrite the fully-folded `S_R` cup pair back to the
  -- canonical `ih`-cups of `R₀` followed by the transport `map fC_out`.
  have hSR :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftUp C) (shiftUp (B ⊗ C))
            (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
        tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
          (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r)
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftUp C) (B ⊗ shiftUp C : Rep k G)
            (𝟙 (B ⊗ shiftUp C : Rep k G)) q r) ≫
        tateCup A (B ⊗ shiftUp C : Rep k G) (A ⊗ (B ⊗ shiftUp C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ shiftUp C) : Rep k G)) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          ((A ◁ shiftUpPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
            shiftUpPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
    rw [hInnerFold, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, Category.assoc,
      hOuterFold]
  -- Rewrite `S_R` (the goal RHS) using the folds, exposing the shared
  -- `assoc.hom ≫ (𝟙 ⊗ₘ innerR₀) ≫ outerR₀` prefix and reducing to the tail bridge.
  rw [reassoc_of% hSR]
  -- STEP 2 (this task, `cup-12-5-4-1-5-1-1-1-2`): the residual TAIL naturality bridge.
  -- Generic degree-cast slides (subst-based, cf. the `hbr` helper of
  -- `isTateCupAssoc_shift_right_up_rhs`): slide an `eqToHom` degree cast past a
  -- functor `map` and past a `tateδ`, both in the trailing-`w` form so they fire on
  -- the right-associated goal.
  have mapS : ∀ {X Y : Rep k G} (f : X ⟶ Y) (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology Y n ⟶ W),
      eqToHom (congrArg (tateCohomology X) e) ≫
          (tateCohomologyFunctor n).map f ≫ w
        = (tateCohomologyFunctor m).map f ≫
          eqToHom (congrArg (tateCohomology Y) e) ≫ w := by
    intro X Y f m n e W w; subst e; simp
  have delS : ∀ (X : Rep k G) (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology X (n + 1) ⟶ W),
      eqToHom (congrArg (tateCohomology (shiftUp X)) e) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact X) n ≫ w
        = TateCohomology.δ (shiftUpShortComplex_shortExact X) m ≫
          eqToHom (congrArg (tateCohomology X) (by rw [e])) ≫ w := by
    intro X m n e W w; subst e; simp
  -- tateδ naturality across `(α_ A B C).inv` (τ₁ = `(α_ A B C).inv`,
  -- τ₃ = `shiftUpMap (α_ A B C).inv`).
  have hnat := CFT.Foundations.tateδ_shiftUpShortComplex_naturality (α_ A B C).inv ((p + q) + r)
  simp only [shiftUpShortComplexHom_τ₁, shiftUpShortComplexHom_τ₃] at hnat
  -- Expand the LHS `shiftUpPairingRight (A⊗B) C _` into the associator route and split.
  rw [shiftUpPairingRight_assoc A B C]
  simp only [Functor.map_comp, Category.assoc]
  -- Push `map (shiftUpMap (α_ A B C).inv) ≫ tateδ (SES ((A⊗B)⊗C))` through the outer
  -- `tateδ` naturality square (`reassoc` form matches the right-associated tail).
  rw [← reassoc_of% hnat]
  -- Slide the leading degree cast past `map (α_ A B (shiftUp C)).hom` and cancel it
  -- against `map (α_ A B (shiftUp C)).inv`.
  rw [mapS (α_ A B (shiftUp C)).hom (p + (q + r)) ((p + q) + r) (by ring),
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Slide the cast rightward through the two folded pairing `map`s and the outer `tateδ`.
  rw [mapS (A ◁ shiftUpPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
      (p + (q + r)) ((p + q) + r) (by ring),
    mapS (shiftUpPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) (p + (q + r)) ((p + q) + r) (by ring),
    delS (A ⊗ (B ⊗ C) : Rep k G) (p + (q + r)) ((p + q) + r) (by ring)]
  -- Reconcile the two degree casts around `map (α_ A B C).inv` on each side.
  rw [mapS (α_ A B C).inv ((p + (q + r)) + 1) (((p + q) + r) + 1) (by ring),
    mapS (α_ A B C).inv ((p + (q + r)) + 1) (p + (q + (r + 1))) (by ring)]
  simp only [eqToHom_trans]

-- Budget: the section-wide `attribute [local reducible] shiftUp` hack (ELABORATION.md
-- technique 2) collapses the `.X₁/.X₃` junctions but multiplies `whnf` cost over the
-- nested cup folds; 800000 is the least `2^k·200000` budget that suffices with the hack
-- retained (allowed for shiftUp; measured, elab-api-m5-1).
-- MEASURED (hygiene-heartbeats-27-2): fails at 600000 (`whnf` timeout), passes at
-- 800000. The scalar-free slot-`C` combine core carries the heavy shifted-pairing
-- `whnf` over the `(A ⊗ B) ⊗ C` → associator route; TRANSPORT-API.md's seam-δ/degCast
-- API owns the cast rewrites but not this residual nested-tensor reduction.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Slot-`C` upward combine core** (`cup-12-5-4-1-5-1-1`). The scalar-free
residual of the slot-`C` upward associativity combine
(`isTateCupAssoc_shift_right_up`, `cup-12-5-4-1-5`), obtained from the two
`E`-transport normal forms (`isTateCupAssoc_shift_right_up_lhs`,
`isTateCupAssoc_shift_right_up_rhs`) after the sign parity
`(-1)^{(p+q).natAbs} = (-1)^{p.natAbs}·(-1)^{q.natAbs}` (`neg_one_pow_natAbs_add`)
has stripped the common `(-1)^p·(-1)^q` scalar.  It equates the LHS `shiftUp C`
bracketing (outer canonical cup `(A⊗B) ⌣ shiftUp C` folded to the `(A⊗B)⊗C`
target SES) with the RHS bracketing (inner `B ⌣ shiftUp C`, outer
`A ⌣ shiftUp(B⊗C)`, then the `(α_ A B C).inv` tail).  It follows from
`ih A B (shiftUp C)` (associativity in base bidegree `(p, q, r)` for the shifted
third module, via `isTateCupAssoc_iff`) reconciled with `IsTateCup.functorial`
(inner `shiftUpPairingRight` fold), `shiftUpPairingRight_assoc`, and
`Foundations.tateδ_shiftUpShortComplex_naturality` across `(α_ A B C).inv`.
No added hypotheses.  Proof deferred to `cup-12-5-4-1-5-1-1`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (up), core combine
theorem isTateCupAssoc_shift_right_up_core (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) :
    (tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
          (𝟙 (tateCohomology (CFT.Foundations.shiftUp C) r)) ≫
        tateCup (A ⊗ B) (CFT.Foundations.shiftUp C)
            ((A ⊗ B) ⊗ CFT.Foundations.shiftUp C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ CFT.Foundations.shiftUp C : Rep k G)) (p + q) r ≫
          (tateCohomologyFunctor ((p + q) + r)).map
            (shiftUpPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
          TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) ((p + q) + r) ≫
          eqToHom (show
              tateCohomology ((A ⊗ B) ⊗ C : Rep k G) (((p + q) + r) + 1)
                = tateCohomology ((A ⊗ B) ⊗ C : Rep k G) ((p + q) + (r + 1)) by
            rw [show (((p + q) + r) + 1 : ℤ) = (p + q) + (r + 1) by ring]))
      = ((α_ (tateCohomology A p)
              (tateCohomology B q)
              (tateCohomology (shiftUp C) r)).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup B (shiftUp C) (shiftUp (B ⊗ C))
              (shiftUpPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
          tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
          eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + (q + (r + 1)) by ring]; rfl) ≫
          (tateCohomologyFunctor (p + (q + (r + 1)))).map (α_ A B C).inv ≫
          eqToHom (by rw [show (p + (q + (r + 1)) : ℤ) = (p + q) + (r + 1) by ring])) := by
  -- LHS bridge is trivial: the core LHS `S_L` opens with the canonical `𝟙`-pairing
  -- cups `(cup_AB ⊗ₘ 𝟙) ≫ tateCup (A⊗B) (shiftUp C) … 𝟙`, which is exactly the LHS
  -- of `ih A B (shiftUp C)` (`isTateCupAssoc_iff`).  Reassociate to expose that
  -- pair, substitute `ih`, and close with the RHS naturality bridge.
  rw [← Category.assoc (tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
        (𝟙 (tateCohomology (CFT.Foundations.shiftUp C) r)))
      (tateCup (A ⊗ B) (CFT.Foundations.shiftUp C)
        ((A ⊗ B) ⊗ CFT.Foundations.shiftUp C : Rep k G)
        (𝟙 ((A ⊗ B) ⊗ CFT.Foundations.shiftUp C : Rep k G)) (p + q) r),
    (isTateCupAssoc_iff A B (CFT.Foundations.shiftUp C) p q r).mp
      (ih A B (CFT.Foundations.shiftUp C))]
  exact isTateCupAssoc_shift_right_up_core_rhs p q r A B C

end ShiftRightUpCoreHelper

/-- **Third-slot (`C`) dimension-shift step, upward** (`cup:tate` associativity,
slot `C`). If the associativity identity holds for *all* modules in bidegree
`(p, q, r)`, then it holds for all modules in bidegree `(p, q, r + 1)`.

Proof (blueprint `cup:tate`, dimension shifting on slot `C`): for a module `C`,
use the shift-up short exact sequence `0 → C → Ind_G(C) → shiftUp C → 0`
(`Foundations.shiftUpShortComplex`), whose middle term `Ind_G(C)` is Tate-acyclic
(`Foundations.isZero_tateCohomology_ind_full`), so the connecting map `tateδ` is
an isomorphism `Ĥ^r(shiftUp C) ≅ Ĥ^{r+1}(C)` (`isIso_tateδ_of_acyclic_middle`).
The `C` slot occurs as the second factor of *both* bracketings — of the outer cup
`(A ⊗ B) ⌣ C` on the left and of the inner cup `B ⌣ C` on the right — so
`IsTateCup.delta_right` transports the `(p, q, r)` identity for `shiftUp C` to the
`(p, q, r + 1)` identity for `C`, the two signs `(-1)^{p+q}` (outer) and `(-1)^q`
(inner) reconciling with the associator naturality via the `φ`-compatible shifted
pairings from `cup-12-3-2` (`shiftUpPairingRight`, `indPairingRight`, the
ladders). -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C dimension shift (up)
theorem isTateCupAssoc_shift_right_up (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) : IsTateCupAssoc (k := k) (G := G) A B C p q (r + 1) := by
  -- Shift-up SES `0 → C → Ind_G C → shiftUp C → 0`; middle Tate-acyclic, so the
  -- connecting map `δ_C := tateδ hSC r : Ĥ^r(shiftUp C) ≅ Ĥ^{r+1}(C)` is an iso.
  set hSC := CFT.Foundations.shiftUpShortComplex_shortExact C with hSC_def
  have hδC : IsIso (TateCohomology.δ hSC r) :=
    isIso_tateδ_of_acyclic_middle hSC
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full C n) r
  -- `E := 𝟙_{ĤᵖA ⊗ ĤᵍB} ⊗ δ_C` is an iso, so we may cancel it on the domain
  -- `(ĤᵖA ⊗ ĤᵍB) ⊗ Ĥ^r(shiftUp C)`, reducing the `(p,q,r+1)` goal to an equation
  -- on the `shiftUp C` triple tensor.
  have : IsIso (MonoidalCategory.tensorHom
      (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
      (TateCohomology.δ hSC r)) := by
    rw [MonoidalCategory.id_tensorHom]; infer_instance
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (MonoidalCategory.tensorHom
      (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
      (TateCohomology.δ hSC r))).1 ?_
  -- REMAINING (see task `cup-12-5-4-1` notes, run 4): push `E` into each side and
  -- reconcile with `ih A B (shiftUp C)` using the reusable right-slot transport
  -- `tateδ_tateCup_shiftUp_right` THREE times (outer `(A⊗B) ⌣ C` at `(p+q,r)`,
  -- inner `B ⌣ C` at `(q,r)`, and the outer-right cup `A ⌣ (B⊗C)` at `(p,q+r)`),
  -- the three `(-1)^{·}` signs cancelling to the same parity on both routes, then
  -- bridge the shifted target SESes/pairings via `shiftUpShortComplexHom (α_ A B C).inv`,
  -- `Foundations.tateδ_naturality`, `shiftUpPairingRight_assoc`, and `IsTateCup.functorial`.
  -- Decomposed (cup-12-5-4-1) into the LHS transport helper (cup-12-5-4-1-3), the
  -- RHS transport helper (cup-12-5-4-1-4), and this combine (cup-12-5-4-1-5).
  -- The two `E`-transport helpers reduce the cancelled goal `E ≫ LHS = E ≫ RHS`
  -- to the shared slot-`C`-`shiftUp` normal forms `LHSnormal = RHSnormal`
  -- (`isTateCupAssoc_shift_right_up_lhs`/`_rhs`).  The residual equation is closed
  -- by (i) sign parity `(-1)^{(p+q).natAbs} = (-1)^{q.natAbs}·(-1)^{p.natAbs}`, then
  -- (ii) substituting `ih A B (shiftUp C)` (via `isTateCupAssoc_iff`) into the LHS
  -- outer canonical cup, and (iii) the naturality bridge across `(α_ A B C).inv`
  -- (`shiftUpPairingRight_assoc`, `tateδ` naturality, `IsTateCup.functorial`).  See
  -- child task `cup-12-5-4-1-5-1`.
  refine (isTateCupAssoc_shift_right_up_lhs A B C p q r).trans
    (Eq.trans ?_ (isTateCupAssoc_shift_right_up_rhs A B C p q r).symm)
  -- Sign parity: `(-1)^{(p+q).natAbs} = (-1)^{p.natAbs}·(-1)^{q.natAbs}` splits the
  -- LHS scalar; `mul_smul` + `smul_comm` reorders it to match the RHS's nested
  -- `(-1)^q • ((-1)^p • ·)`, stripping the common scalar down to the scalar-free
  -- core equation `isTateCupAssoc_shift_right_up_core` (`cup-12-5-4-1-5-1-1`).
  rw [neg_one_pow_natAbs_add, mul_smul, smul_comm]
  exact congrArg (fun x => ((-1 : k) ^ q.natAbs) • x)
    (congrArg (fun x => ((-1 : k) ^ p.natAbs) • x)
      (isTateCupAssoc_shift_right_up_core p q r ih A B C))

section ShiftDownLhsSealKernel
-- ELABORATION.md techniques 12 (seal objects `[local irreducible]`) + 13 (nested
-- `((A⊗B)⊗C)` `whnf` control): the statement elaboration of the slot-`C`
-- shift-down LHS helper below is dominated (MEASURED, elab-api-m5-1-4 SESSION 2:
-- `Rep.hV1` ~701304 under `diagnostics`) by `whnf` unfolding the `AddCommGroup`
-- field (`Rep.hV1`) of the *kernel* carrier `shiftDown ((A⊗B)⊗C) = kernel (normHom
-- ((A⊗B)⊗C))` — the 6-factor nested `ModuleCat` tensor — while typechecking the
-- shift-down composites. Sealing `CategoryTheory.Limits.kernel` (and `ind`) makes
-- `whnf` stop at the `kernel …`/`Ind_G` head. Sealing `shiftDown` itself is NOT
-- viable: it leaves the tensor universe of `(A⊗B)⊗C` in the statement's `eqToHom`
-- degree bridge unpinned (`stuck at solving universe constraint`, technique 6
-- would require touching the byte-faithful statement); sealing `kernel` pins the
-- universe via its signature and avoids that. MEASURED: this drops the enforced
-- budget from >3.2M (timeout at `whnf` at 800000 with `ind` alone, per SESSION 1)
-- to passing at 600000; 800000 is kept for margin in the full-file instance
-- context and to match the sibling shift-δ steps.

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C dim shift (down), LHS
-- Budget: with `kernel`/`ind` sealed (techniques 12/13) the residual cost is the
-- kernel-carrier `whnf` during statement elaboration; measured to require >400000
-- (no ELABORATION.md technique brings the nested-tensor kernel `whnf` under 400000
-- without a byte change to the statement's `eqToHom` bridge), passing at 600000, so
-- 800000 is the least `2^k·200000` budget with margin (elab-api-m5-1-4).
-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 (`whnf` timeout), passes at
-- 600000 (lowered from 800000). The slot-`C` shift-down LHS reduction crosses the
-- shifted short-complex pairing junction; residual nested-tensor `whnf` not covered by
-- TRANSPORT-API.md (seam-δ owns the junction rewrite, not this type-elaboration cost).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **LHS-reduction helper for the slot-`C` shift-down associativity assembly**
(`cup-12-5-4-2-2-1`). Discharges the LEFT-hand side of the post-cancellation goal
of `isTateCupAssoc_shift_right_down`: after `rw [isTateCupAssoc_iff]` and
`refine (cancel_epi (inv E)).1 ?_` (with
`E := 𝟙 (Ĥ^p A ⊗ Ĥ^q B) ⊗ₘ tateδ (shiftDownShortComplex_shortExact C) (r-1)`),
the goal LHS `inv E ≫ (cup_AB ⊗ₘ 𝟙) ≫ O` reduces to the normal form
`(-1)^{p+q} • ((cup_AB ⊗ₘ 𝟙) ≫ S_O ≫ e⁻¹ ≫ J⁻¹)` shared with the RHS helper
(`cup-12-5-4-2-2-2`).

Proof: rewrite `inv E` via `IsIso.inv_comp_eq`; the tensor interchange law
(`tensor_comp`) turns `E ≫ (cup_AB ⊗ₘ 𝟙)` into `(cup_AB ⊗ₘ 𝟙_{Ĥ^{r-1}C}) ≫
(𝟙_{Ĥ^{p+q}(A⊗B)} ⊗ₘ δC)`; the outer-cup shift-down transport
`tateCup_shiftDown_delta_right (A⊗B) C ((A⊗B)⊗C) 𝟙 (p+q) (r-1)` (sign `(-1)^{p+q}`)
folds `(𝟙 ⊗ₘ δC) ≫ S_O ≫ e⁻¹ ≫ J⁻¹` to `(-1)^{p+q} • O`, and the two `(-1)^{p+q}`
signs square to `1`. No added hypotheses. -/
theorem tateCup_shift_right_down_lhs (A B C : Rep k G) (p q r : ℤ)
    [IsIso (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1)))]
    :
    inv (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1))) ≫
      (MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) p q)
          (𝟙 (tateCohomology C (r - 1)))) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p + q) (r - 1)
      = ((-1 : k) ^ (p + q).natAbs) •
        ((MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) p q)
            (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1)))) ≫
          tateCup (A ⊗ B) (shiftDown C) (shiftDown ((A ⊗ B) ⊗ C))
              (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (p + q)
                ((r - 1) + 1) ≫
            inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
                  (((p + q) + (r - 1)) + 1)
                = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
                rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
              (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
                (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q)
                  + (r - 1))).inv) := by
  -- Name the recurring junction-free subterms of the goal.
  set XDC := TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1) with hXDC_def
  set cupAB := tateCup A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) p q with hcupAB_def
  set O := tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p + q) (r - 1)
    with hO_def
  set SO := tateCup (A ⊗ B) (shiftDown C) (shiftDown ((A ⊗ B) ⊗ C))
      (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (p + q) ((r - 1) + 1) with hSO_def
  -- The outer-cup shift-down `delta_right` transport (sign `(-1)^{p+q}`).
  have hd := tateCup_shiftDown_delta_right (A ⊗ B) C ((A ⊗ B) ⊗ C)
    (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p + q) (r - 1)
  rw [← hO_def, ← hXDC_def, ← hSO_def] at hd
  -- The connecting iso `J = tateδIso …` has `.hom = tateδ …` definitionally, so it
  -- cancels its underlying `tateδ` on the right.
  have hJ : (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
        (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).hom
      = TateCohomology.δ (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
          ((p + q) + (r - 1)) := rfl
  have hJcancel : TateCohomology.δ (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
        ((p + q) + (r - 1)) ≫
      (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
        (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv
      = 𝟙 (tateCohomology ((A ⊗ B) ⊗ C) ((p + q) + (r - 1))) := by
    rw [← hJ]; exact Iso.hom_inv_id _
  -- The sign squares to one.
  have hpow : ((-1 : k) ^ (p + q).natAbs) * ((-1 : k) ^ (p + q).natAbs) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- Tensor-interchange bridge (`whisker_exchange`); `exact` crosses the `.X₁`/`.X₃`
  -- junction of `XDC` by a defeq check, avoiding the `rw` motive typecheck.
  have hInterA :
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p ⊗
            tateCohomology B q : ModuleCat k)) XDC) ≫
        (MonoidalCategory.tensorHom cupAB
          (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1))))
      = (MonoidalCategory.tensorHom cupAB (𝟙 (tateCohomology C (r - 1)))) ≫
        (MonoidalCategory.tensorHom (𝟙 (tateCohomology (A ⊗ B) (p + q))) XDC) := by
    have hwx := MonoidalCategory.whisker_exchange cupAB XDC
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id] at hwx
    exact hwx
  -- Key folding step: `(𝟙 ⊗ₘ XDC) ≫ SO ≫ e⁻¹ ≫ J⁻¹ = (-1)^{p+q} • O`.
  have hkey :
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology (A ⊗ B) (p + q))) XDC) ≫
        SO ≫
          inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
                (((p + q) + (r - 1)) + 1)
              = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
              rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
            (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
              (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv
      = ((-1 : k) ^ (p + q).natAbs) • O := by
    have step := congrArg
      (· ≫ (inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
                (((p + q) + (r - 1)) + 1)
              = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
              rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
            (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
              (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv))
      hd.symm
    rw [Category.assoc] at step
    rw [step]
    refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
    refine congrArg (fun z => ((-1 : k) ^ (p + q).natAbs) • z) ?_
    -- `Jinv` is not type-correct at `instances` transparency, so cancel the isos in
    -- pure term mode (defeq-tolerant) rather than by `rw`/`simp`.
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => O ≫ z) ?_).trans (Category.comp_id O)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (fun z => TateCohomology.δ
        (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C)) ((p + q) + (r - 1)) ≫ z)
      (IsIso.hom_inv_id_assoc _ _)).trans hJcancel
  -- Push `E := 𝟙_{ĤᵖA⊗ĤᵍB} ⊗ₘ XDC` through the RHS body.
  have hStar :
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p ⊗
            tateCohomology B q : ModuleCat k)) XDC) ≫
        ((MonoidalCategory.tensorHom cupAB
            (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1)))) ≫
          SO ≫
            inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
                  (((p + q) + (r - 1)) + 1)
                = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
                rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
              (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
                (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv)
      = ((-1 : k) ^ (p + q).natAbs) •
          ((MonoidalCategory.tensorHom cupAB
            (𝟙 (tateCohomology C (r - 1)))) ≫ O) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (SO ≫
        inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
              (((p + q) + (r - 1)) + 1)
            = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
            rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
          (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
            (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv))
        hInterA).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => (MonoidalCategory.tensorHom cupAB
        (𝟙 (tateCohomology C (r - 1)))) ≫ z) hkey).trans ?_
    exact Linear.comp_smul _ _ _ _ _ _
  -- Cancel the domain iso `E` and square off the two signs.
  refine (IsIso.inv_comp_eq _).mpr ?_
  refine ((Linear.comp_smul _ _ _ _ _ _).trans
    ((congrArg (fun z => ((-1 : k) ^ (p + q).natAbs) • z) hStar).trans
      ((smul_smul _ _ _).trans ?_))).symm
  rw [hpow]
  exact one_smul k _

end ShiftDownLhsSealKernel

private lemma id_tensorHom_smul_local {D : Type*} [Category D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {X Y : D} (Z : D) (c : k) (f : X ⟶ Y) :
    MonoidalCategory.tensorHom (𝟙 Z) (c • f)
      = c • MonoidalCategory.tensorHom (𝟙 Z) f := by
  rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, id_tensorHom]

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS inner-cup reduction helper for the slot-`C` shift-down step**
(`cup-12-5-4-2-2-2-1`). An `inv`-free normal form for the INNER-cup + associator
prefix of the right-hand side of `isTateCupAssoc_shift_right_down`'s
post-cancellation goal: it equates the inner cup post-composed with the slot-`(B⊗C)`
connecting map `tateδ`/`eqToHom` (the pieces emitted by
`tateCup_shiftDown_delta_right`) against the `shiftDown`-transported inner cup
`Sᵢ`, threaded through the associator, with the connecting map `E := 𝟙 ⊗ₘ δC`
(`δC := tateδ (shiftDownShortComplex_shortExact C) (r-1)`) on the other side. The
parent `cup-12-5-4-2-2-2-2` uses this together with an `E`/`tateδ` cancellation to
recover the `Sᵢ ≫ eᵢ⁻¹ ≫ Jᵢ⁻¹` form; keeping the statement `inv`-free avoids the
universe-metavariable elaboration failure that isolated `inv (tateδ …(B⊗C)…)`
otherwise triggers (mirrors the `cancel`-style framing of
`isTateCupAssoc_shift_mid_down`).

Proof: `tateCup_shiftDown_delta_right B C (B ⊗ C) 𝟙 q (r-1)` gives
`(-1)^q • (inner ≫ Jᵢ ≫ eᵢ) = (𝟙 ⊗ₘ δC) ≫ Sᵢ` (its target-`C` `tateδ` at degree
`r-1` is exactly `δC`); `associator_naturality` moves `E` across the associator,
the tensor interchange folds `(𝟙 ⊗ₘ δC) ≫ Sᵢ` into the `𝟙 (Ĥ^p A) ⊗ₘ (·)` slot,
and the `(-1)^q` scalar is pulled back out. No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right); foundations:dim-shift -/
theorem tateCup_shift_right_down_rhs_inner (A B C : Rep k G) (p q r : ℤ) :
    (α_ (tateCohomology A p) (tateCohomology B q)
          (tateCohomology C (r - 1))).hom ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1) ≫
            TateCohomology.δ (shiftDownShortComplex_shortExact (B ⊗ C : Rep k G)) (q + (r - 1)) ≫
            (eqToHom (by rw [show ((q + (r - 1)) + 1 : ℤ) = q + ((r - 1) + 1) by ring]; try rfl) :
              tateCohomology (shiftDown (B ⊗ C : Rep k G)) ((q + (r - 1)) + 1) ⟶
                tateCohomology (shiftDown (B ⊗ C : Rep k G)) (q + ((r - 1) + 1))))
      = ((-1 : k) ^ q.natAbs) •
          (MonoidalCategory.tensorHom
                (𝟙 (tateCohomology A p ⊗ tateCohomology B q
                    : ModuleCat k))
                (TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1)) ≫
            (α_ (tateCohomology A p) (tateCohomology B q)
                (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
            MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
                (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1)
                  + 1))) := by
  set δC : tateCohomology C (r - 1) ⟶
      tateCohomology (shiftDown C) ((r - 1) + 1) :=
    TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1) with hδC_def
  -- `delta_right` on the inner cup (target-`C` `tateδ` at degree `r-1` is `δC`).
  have hd := tateCup_shiftDown_delta_right B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1)
  rw [← hδC_def] at hd
  -- `(-1)^q` squares to `1`.
  have hpow : ((-1 : k) ^ q.natAbs) * ((-1 : k) ^ q.natAbs) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- Associator naturality moves `E := 𝟙 ⊗ₘ δC` across the associator.
  have hEα : MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q : ModuleCat k))
          δC ≫
        (α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology (shiftDown C) ((r - 1) + 1))).hom
      = (α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology C (r - 1))).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (MonoidalCategory.tensorHom (𝟙 (tateCohomology B q)) δC) := by
    have h := MonoidalCategory.associator_naturality
      (𝟙 (tateCohomology A p)) (𝟙 (tateCohomology B q)) δC
    rwa [id_tensorHom_id] at h
  -- Abstract the inner cup composite `M` (whose `tateδ` domain is the defeq
  -- `(shiftDownShortComplex (B⊗C)).X₃`, which trips `rw` motive typechecks at
  -- `instances` transparency) as an opaque local before the scalar algebra.
  set M := tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1) ≫
      TateCohomology.δ (shiftDownShortComplex_shortExact (B ⊗ C : Rep k G)) (q + (r - 1)) ≫
      (eqToHom (by rw [show ((q + (r - 1)) + 1 : ℤ) = q + ((r - 1) + 1) by ring]; try rfl) :
        tateCohomology (shiftDown (B ⊗ C : Rep k G)) ((q + (r - 1)) + 1) ⟶
          tateCohomology (shiftDown (B ⊗ C : Rep k G)) (q + ((r - 1) + 1)))
    with hM_def
  -- Re-state `hd` in terms of the opaque `M` (defeq via proof irrelevance of the
  -- `eqToHom`), so `M = (-1)^q • ((𝟙 ⊗ₘ δC) ≫ Sᵢ)`.
  have hd2 : ((-1 : k) ^ q.natAbs) • M =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology B q)) δC ≫
        tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
          (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1) := hd
  have hMval : M = ((-1 : k) ^ q.natAbs) •
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology B q)) δC ≫
        tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
          (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) := by
    rw [← hd2, smul_smul, hpow, one_smul]
  rw [hMval, id_tensorHom_smul_local, Linear.comp_smul]
  -- Inner morphism equality, proved on an explicitly-stated goal (rewriting the
  -- `δC`-bearing equation directly into the `congr`-generated goal trips a
  -- motive typecheck at `instances` transparency).
  have innerEq :
      (α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology C (r - 1))).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (MonoidalCategory.tensorHom (𝟙 (tateCohomology B q)) δC ≫
              tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
                (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1))
        = MonoidalCategory.tensorHom
              (𝟙 (tateCohomology A p ⊗ tateCohomology B q
                  : ModuleCat k)) δC ≫
            (α_ (tateCohomology A p) (tateCohomology B q)
                (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
            MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
                (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1)
                  + 1)) := by
    rw [id_tensorHom, MonoidalCategory.whiskerLeft_comp, ← id_tensorHom, ← id_tensorHom,
      ← Category.assoc, ← hEα, Category.assoc]
  exact congrArg (fun z => ((-1 : k) ^ q.natAbs) • z) innerEq

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Naturality bridge for the slot-`C` shift-down RHS crux**
(`cup-12-5-4-2-2-2-2-1-1`). Commutes the shift-down connecting map `tateδ` past
the associator functor map on Tate cohomology: the shift-down `δ` of the target
`A ⊗ (B ⊗ C)`, followed by the functor map of `shiftDownMap (α_ A B C).inv`,
equals the functor map of the associator `(α_ A B C).inv` followed by the
shift-down `δ` of the re-bracketed target `(A ⊗ B) ⊗ C`.

This is exactly `Foundations.tateδ_naturality` specialised to the short-complex
morphism `shiftDownShortComplexMap (α_ A B C).inv` (whose `τ₃ = (α_ A B C).inv`
and `τ₁ = shiftDownMap (α_ A B C).inv`), which is the naturality square
identified as the real crux of `tateCup_shift_right_down_rhs`
(`cup-12-5-4-2-2-2-2-1`): in that goal the outer cup is followed by
`(tateCohomologyFunctor _).map (α_ A B C).inv` rather than by `δ_{A⊗(B⊗C)}`, so
the `tateCup_shiftDown_delta_right` transport only lines up once the connecting
map is commuted past the associator functor map by this bridge. The shifted-target
pairings `shiftDownPairingRight … (A⊗(B⊗C))` vs `… ((A⊗B)⊗C)` are then reconciled
separately by `shiftDown_assoc_right_square` fed through
`tateCup_isTateCup.functorial`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:tate-les (Thm. 1.12); foundations:dim-shift
theorem tateδ_shiftDown_assoc_right_naturality (A B C : Rep k G) (i : ℤ) :
    TateCohomology.δ (shiftDownShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G)) i ≫
        (tateCohomologyFunctor (i + 1)).map (shiftDownMap (α_ A B C).inv)
      = (tateCohomologyFunctor i).map (α_ A B C).inv ≫
          TateCohomology.δ (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) i := by
  have h := TateCohomology.δ_naturality
    (shiftDownShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G))
    (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
    (shiftDownShortComplexMap (α_ A B C).inv) i
  -- `(shiftDownShortComplexMap _).τ₁ = shiftDownMap _` and `.τ₃ = _` are defeq,
  -- as are `(shiftDownShortComplex _).X₁` and `shiftDown _`, so `exact` closes it.
  exact h

section ShiftRightDownRHSHelper
-- The `.X₁`/`.X₃` ↔ `shiftDown C`/`C` junction defeqs in the associator-naturality
-- transport are owned by the sealed SlotA seam symbol `tateShiftDownδ` (whose
-- codomain is *literally* `Ĥ (shiftDown C) …`), so the associativity move type-checks
-- at `instances` transparency without any reducibility hack (ELABORATION.md technique
-- 1).  The genuine work is done once in the fully seam-typed private helper
-- `isTateCupAssoc_shift_right_down_rhs_seam` below (whose statement mentions only
-- `shiftDown` objects, never `.X₁`/`.X₃`), and the byte-faithful public lemma is then
-- derived from it by unfolding the seam symbols (`tateShiftDownδ_eq` /
-- `tateDegCast_eq_eqToHom`, both `rfl`).  The prohibited `[local reducible] shiftDown
-- shiftDownShortComplex` hack and the 1.6M override are thereby removed (parent task
-- elab-api-m5-1-1); everything elaborates under the default heartbeat budget.

-- Local seam-form signed right `δ`-cup transport.  SlotB's identical
-- `tateShiftDownδ_tateCup_delta_right` lives downstream (`CFT/Cup/TateAssocSlotB.lean`,
-- which imports this file), so it is unavailable here; reproduce it locally from
-- SlotA's raw `tateCup_shiftDown_delta_right` by unfolding the seam symbols.  Same
-- mathematical content; no added hypotheses.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Local seam-form `shiftDown` right `δ`-cup transport (signed).** Faithful
migration of `tateCup_shiftDown_delta_right` over the sealed seam symbols
`tateShiftDownδ` / `tateDegCast`, reproduced locally because SlotB's copy is
downstream of this module.  No added hypotheses. -/
private theorem shiftRightDownδ_tateCup_delta_right
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCup A B C φ p q ≫
          tateShiftDownδ C (p + q) ≫
          tateDegCast (CFT.Foundations.shiftDown C)
            (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring))
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateShiftDownδ B q) ≫
        tateCup A (CFT.Foundations.shiftDown B) (CFT.Foundations.shiftDown C)
          (shiftDownPairingRight A B C φ) p (q + 1) := by
  simp only [tateShiftDownδ_eq, tateDegCast_eq_eqToHom]
  exact tateCup_shiftDown_delta_right A B C φ p q

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Seam-form RHS `E`-transport helper for the slot-`C` downward associativity
step** (`cup-12-5-4-2-2-2-2-1-2-1`).  Fully seam-typed twin of
`isTateCupAssoc_shift_right_down_rhs`: the raw connecting maps
`tateδ (shiftDownShortComplex_shortExact _)` are carried as `tateShiftDownδ` and the
trailing degree bridge as `tateDegCast`, so every object in the statement is a clean
`shiftDown _` (never `.X₁`/`.X₃`).  Consequently `associator_naturality` crosses the
junction at `instances` transparency and no reducibility hack is needed.  Same
mathematical content as the byte-faithful public lemma; no added hypotheses. -/
private theorem isTateCupAssoc_shift_right_down_rhs_seam (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (tateShiftDownδ C (r - 1)) ≫
      ((α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
            (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) ≫
        tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1))) =
      ((-1 : k) ^ q.natAbs) •
        (((-1 : k) ^ p.natAbs) •
          ((α_ (tateCohomology A p)
                (tateCohomology B q)
                (tateCohomology C (r - 1))).hom ≫
            tensorHom (𝟙 (tateCohomology A p))
              (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1)) ≫
            tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + (r - 1)) ≫
            tateShiftDownδ (A ⊗ (B ⊗ C) : Rep k G) (p + (q + (r - 1))) ≫
            tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
              (show ((p + (q + (r - 1))) + 1 : ℤ) = p + (q + ((r - 1) + 1)) by ring))) := by
  have hInner := (shiftRightDownδ_tateCup_delta_right B C (B ⊗ C : Rep k G)
    (𝟙 (B ⊗ C : Rep k G)) q (r - 1)).symm
  have hOuter := (shiftRightDownδ_tateCup_delta_right A (B ⊗ C : Rep k G)
    (A ⊗ (B ⊗ C) : Rep k G) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + (r - 1))).symm
  -- Split `𝟙 (Ĥ A p ⊗ Ĥ B q)` and slide the leading `E` past the associator via
  -- `associator_naturality`; the seam symbol `tateShiftDownδ C (r-1)` owns the clean
  -- `shiftDown C` codomain, so this crosses the junction without a reducibility hack.
  rw [← MonoidalCategory.id_tensorHom_id (tateCohomology A p)
      (tateCohomology B q)]
  rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc]
  try simp only [Category.assoc]
  -- Fold the inner (`(-1)^q`) `δ`-cup via the local seam `delta_right`.
  rw [← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        (𝟙 (tateCohomology B q) ⊗ₘ tateShiftDownδ C (r - 1)))
      (𝟙 (tateCohomology A p) ⊗ₘ tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
        (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)),
    tensorHom_comp_tensorHom, Category.id_comp, hInner]
  -- Pull the `(-1)^q` sign out of the `𝟙 (Ĥ A p) ⊗ₘ (…)` whisker (in `◁` form only for
  -- the smul/comp distribution; converted straight back to `⊗ₘ`), then slide the
  -- `tateDegCast` on `shiftDown (B⊗C)` past the outer cup's SECOND slot via the generic
  -- `tateCup_degCast_right` and fold the outer signed `δ`-cup via the seam `delta_right`.
  rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, whiskerLeft_comp,
    ← id_tensorHom, ← id_tensorHom, ← id_tensorHom]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [tateCup_degCast_right A (CFT.Foundations.shiftDown (B ⊗ C : Rep k G))
      (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
      (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p
      (show ((q + (r - 1)) + 1 : ℤ) = q + ((r - 1) + 1) by ring),
    ← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        tateShiftDownδ (B ⊗ C : Rep k G) (q + (r - 1)))
      (tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
        (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p ((q + (r - 1)) + 1)),
    hOuter]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, tateDegCast_trans]

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS `E`-transport helper for the slot-`C` downward associativity step**
(`cup-12-5-4-2-2-2-2-1-2-1`). The down-direction analogue of the proven
`isTateCupAssoc_shift_right_up_rhs`: it captures exactly STEPS B–D of the parent
RHS crux `tateCup_shift_right_down_rhs` — the associator-naturality move of
`E := 𝟙_{ĤᵖA⊗ĤᵍB} ⊗ₘ tateδ (shiftDownShortComplex_shortExact C) (r-1)` together
with the inner (`(-1)^q`) and outer (`(-1)^p`) `tateCup_shiftDown_delta_right`
folds and the `tateDegCast`/`eqToHom`-commutation bookkeeping.

Orientation note (why this is NOT a *verbatim* transcription of the up lemma):
the shift-*down* connecting map `tateδ (shiftDownShortComplex_shortExact C) (r-1)`
runs `Ĥ^{r-1}(C) → Ĥ^{(r-1)+1}(shiftDown C)` — the *opposite* direction to the
shift-up `δ`.  Consequently `E` attaches as a *prefix* on the `shiftDown` side
(rather than as a prefix on the un-shifted side, as in the up lemma), and the
transported target `δ_o := tateδ (shiftDownShortComplex_shortExact (A⊗(B⊗C)))
(p+(q+(r-1)))` appears as a *suffix* on the un-shifted (right-hand) side.  So the
equality is stated as `E ≫ (shiftDown chain) = signs • (un-shifted chain with δ_o)`;
appending a `(α_ A B C).inv` functor tail is impossible here (it would not
type-check on either side — that reconciliation is the separate `core_rhs` crux
`cup-12-5-4-2-2-2-2-1-2-2`).  This is the genuine, machine-checked
STEPS-B–D reduction; no added hypotheses.

Proof: unfold the sealed seam symbols of the seam-typed twin
`isTateCupAssoc_shift_right_down_rhs_seam` back to their raw `tateδ` / `eqToHom`
forms via `tateShiftDownδ_eq` / `tateDegCast_eq_eqToHom` (both `rfl`); the seam
lemma carries the whole argument (associator naturality + the local seam
`delta_right` folds) at `instances` transparency, so no `[local reducible]` hack
is needed here. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (down), RHS transport
theorem isTateCupAssoc_shift_right_down_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact C) (r - 1)) ≫
      ((α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
            (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) ≫
        tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1))) =
      ((-1 : k) ^ q.natAbs) •
        (((-1 : k) ^ p.natAbs) •
          ((α_ (tateCohomology A p)
                (tateCohomology B q)
                (tateCohomology C (r - 1))).hom ≫
            tensorHom (𝟙 (tateCohomology A p))
              (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1)) ≫
            tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + (r - 1)) ≫
            TateCohomology.δ (shiftDownShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G))
              (p + (q + (r - 1))) ≫
            eqToHom (show tateCohomology (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
                  ((p + (q + (r - 1))) + 1)
                = tateCohomology (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
                  (p + (q + ((r - 1) + 1))) from by
              rw [show ((p + (q + (r - 1))) + 1 : ℤ) = p + (q + ((r - 1) + 1)) by ring]))) := by
  have h := isTateCupAssoc_shift_right_down_rhs_seam A B C p q r
  simp only [tateShiftDownδ_eq, tateDegCast_eq_eqToHom] at h
  exact h

end ShiftRightDownRHSHelper

-- Seam substrate for the seam twins below.  `isIso_tateShiftDownδ` (SlotA) is a
-- `theorem`, not an `instance`; it is registered here so the seam statements'
-- `inv (tateShiftDownδ X n)` (and `asIso (tateShiftDownδ X n)` in the proofs) can
-- synthesise `IsIso` without a nested-tensor re-derivation of the acyclicity.
-- PORT (port-cup-l15-1, PORT_STANDARD.md rule 1): the source registered it with two section-wide
-- `attribute [local instance] isIso_tateShiftDownδ` lines; it is a named `local instance` here.
local instance isIso_tateShiftDownδInst (A : Rep k G) (n : ℤ) : IsIso (tateShiftDownδ A n) :=
  isIso_tateShiftDownδ A n

section ShiftRightDownCoreHelper
-- Migration note (elab-api-m5-1-2): the legacy proof crossed the `.X₁`/`.X₂`/`.X₃`
-- ↔ `shiftDown C`/`ind`/`C` junction defeqs (in the `tateδIsoOfAcyclicMiddle`
-- `.inv`/`.hom` and its `isZero_tateCohomology_ind_full` acyclicity argument) via a
-- section-wide `attribute [local reducible] shiftDown shiftDownShortComplex` hack.
-- That prohibited hack is REMOVED here.  The naturality itself is owned once by the
-- un-hacked lemma `tateδ_shiftDown_assoc_right_naturality` (L744, proved from
-- `tateδ_naturality`); the remaining junction rechecks happen only inside the `rw`
-- motive builder for the raw (byte-faithful) `tateδIsoOfAcyclicMiddle` iso, so they
-- are cleared with ELABORATION.md technique 10 (`backward.isDefEq.respectTransparency
-- false`) — a scoped `isDefEq` relaxation, not a global reducibility change.  With
-- the hack gone the 1.6M override drops to the default budget.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS naturality bridge for the slot-`C` downward combine core**
(`cup-12-5-4-2-2-2-2-1-2-2`). The shift-*down* twin of
`isTateCupAssoc_shift_right_up_core_rhs`. Rewrites the right-bracketed `ih`-form
`R₀ ≫ Θ` — the canonical-cup `A ⌣ (B ⊗ shiftDown C)` bracketing `R₀` at base
bidegree `(p, q, (r-1)+1)` postcomposed by the down tail transport
`Θ = map (shiftDownPairingRight (A⊗B) C ((A⊗B)⊗C) 𝟙) ≫ e⁻¹ ≫ J_{(A⊗B)⊗C}⁻¹` —
into the fully `shiftDown`-transported right bracketing `S_R` (inner/outer
`shiftDownPairingRight` cups, then `e⁻¹ ≫ J_{A⊗(B⊗C)}⁻¹ ≫ map (α_ A B C).inv`).

Orientation note (why this is NOT a verbatim mirror of the up twin): the shift-
down connecting map runs `Ĥ^n(X) → Ĥ^{n+1}(shiftDown X)` — opposite to shift-up —
so the tail connecting map appears INVERTED as `e⁻¹ ≫ J⁻¹`
(`J⁻¹ = (tateδIsoOfAcyclicMiddle …).inv`), and the base degree is `(r-1)` with the
shifted cups at `(r-1)+1` (matching the whole shift-down pipeline
`tateCup_shift_right_down_lhs`/`_rhs`), rather than the plain `r` of the up twin.

Proof: STEP 1 (machine-checked functorial folds, done here) bridges the fully-
folded `shiftDownPairingRight` cup pair of `S_R` back to the canonical `ih`-cups
of `R₀` followed by the transport `map fC_out` via `(tateCup_isTateCup).functorial`
twice (`hInnerFold`, `hOuterFold`, combined as `hSR`), then `rw [reassoc_of% hSR]`.
STEP 2 (the residual tail naturality bridge, deferred to
`cup-12-5-4-2-2-2-2-1-2-2-1`) reconciles the `map (α_ A B (shiftDown C)).inv` /
`shiftDown_assoc_right_square` tail against `map (α_ A B C).inv` using
`tateδ_shiftDown_assoc_right_naturality` in inverse form (J⁻¹) plus eqToHom
bookkeeping. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (down), RHS bridge
theorem tateCup_shift_right_down_core_rhs (p q r : ℤ) (A B C : Rep k G) :
    (((α_ (tateCohomology A p)
            (tateCohomology B q)
            (tateCohomology (CFT.Foundations.shiftDown C) ((r - 1) + 1))).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (CFT.Foundations.shiftDown C)
            (B ⊗ CFT.Foundations.shiftDown C : Rep k G)
            (𝟙 (B ⊗ CFT.Foundations.shiftDown C : Rep k G)) q ((r - 1) + 1)) ≫
        tateCup A (B ⊗ CFT.Foundations.shiftDown C : Rep k G)
          (A ⊗ (B ⊗ CFT.Foundations.shiftDown C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ CFT.Foundations.shiftDown C) : Rep k G)) p (q + ((r - 1) + 1)) ≫
        (tateCohomologyFunctor (p + (q + ((r - 1) + 1)))).map
          (α_ A B (CFT.Foundations.shiftDown C)).inv ≫
        eqToHom (by rw [show (p + (q + ((r - 1) + 1)) : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
      ((tateCohomologyFunctor ((p + q) + ((r - 1) + 1))).map
          (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
        inv (eqToHom (show
            tateCohomology (shiftDown ((A ⊗ B) ⊗ C : Rep k G)) (((p + q) + (r - 1)) + 1)
              = tateCohomology (shiftDown ((A ⊗ B) ⊗ C : Rep k G)) ((p + q) + ((r - 1) + 1)) from by
          rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
        (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
          (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv))
      = ((α_ (tateCohomology A p)
              (tateCohomology B q)
              (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
              (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) ≫
          tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
            (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1)) ≫
          inv (eqToHom (show
              tateCohomology (shiftDown (A ⊗ (B ⊗ C) : Rep k G)) ((p + (q + (r - 1))) + 1)
                = tateCohomology (shiftDown (A ⊗ (B ⊗ C) : Rep k G)) (p + (q + ((r - 1) + 1)))
                  from by
            rw [show ((p + (q + (r - 1))) + 1 : ℤ) = p + (q + ((r - 1) + 1)) by ring])) ≫
          (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G))
            (fun n => isZero_tateCohomology_ind_full (A ⊗ (B ⊗ C)) n) (p + (q + (r - 1)))).inv ≫
          (tateCohomologyFunctor (p + (q + (r - 1)))).map (α_ A B C).inv ≫
          -- eqToHom is proof-irrelevant, so this closes the same object equality as the
          -- legacy hack did; without `shiftDown` reducible the `.X₃` junction of the
          -- LHS `tateδIsoOfAcyclicMiddle` codomain is owned explicitly by the seam simp
          -- lemma `TransportApi.shiftDownShortComplex_X₃` (`.X₃ = (A⊗B)⊗C`).
          eqToHom (by rw [show (p + (q + (r - 1)) : ℤ) = (p + q) + (r - 1) by ring,
            shiftDownShortComplex_X₃])) := by
  have hInnerFold :
      tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
          (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)
        = tateCup B (shiftDown C) (B ⊗ shiftDown C : Rep k G)
            (𝟙 (B ⊗ shiftDown C : Rep k G)) q ((r - 1) + 1) ≫
          (tateCohomologyFunctor (q + ((r - 1) + 1))).map
            (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) := by
    have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 B)
      (𝟙 (shiftDown C)) (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
      (𝟙 (B ⊗ shiftDown C : Rep k G))
      (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
      (by rw [MonoidalCategory.id_tensorHom_id]) q ((r - 1) + 1)
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id,
      Category.id_comp] at h
    exact h
  have hOuterFold :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          ((tateCohomologyFunctor (q + ((r - 1) + 1))).map
            (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))) ≫
        tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1))
      = tateCup A (B ⊗ shiftDown C : Rep k G) (A ⊗ (B ⊗ shiftDown C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ shiftDown C) : Rep k G)) p (q + ((r - 1) + 1)) ≫
          (tateCohomologyFunctor (p + (q + ((r - 1) + 1)))).map
            ((A ◁ shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
              shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
                (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
    have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 A)
      (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
      ((A ◁ shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
        shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
      (𝟙 (A ⊗ (B ⊗ shiftDown C) : Rep k G))
      (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
      (by rw [MonoidalCategory.id_tensorHom, Category.id_comp]) p (q + ((r - 1) + 1))
    simp only [CategoryTheory.Functor.map_id] at h
    exact h
  have hSR :
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
            (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) ≫
        tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1))
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (shiftDown C) (B ⊗ shiftDown C : Rep k G)
            (𝟙 (B ⊗ shiftDown C : Rep k G)) q ((r - 1) + 1)) ≫
        tateCup A (B ⊗ shiftDown C : Rep k G) (A ⊗ (B ⊗ shiftDown C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ shiftDown C) : Rep k G)) p (q + ((r - 1) + 1)) ≫
        (tateCohomologyFunctor (p + (q + ((r - 1) + 1)))).map
          ((A ◁ shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) ≫
            shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
    rw [hInnerFold, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, Category.assoc,
      hOuterFold]
  rw [reassoc_of% hSR]
  have mapS : ∀ {X Y : Rep k G} (f : X ⟶ Y) (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology Y n ⟶ W),
      eqToHom (congrArg (tateCohomology X) e) ≫
          (tateCohomologyFunctor n).map f ≫ w
        = (tateCohomologyFunctor m).map f ≫
          eqToHom (congrArg (tateCohomology Y) e) ≫ w := by
    intro X Y f m n e W w; subst e; simp
  rw [← shiftDown_assoc_right_square A B C]
  simp only [Functor.map_comp, Category.assoc]
  rw [mapS (α_ A B (shiftDown C)).hom (p+(q+(r-1+1))) (p+q+(r-1+1)) (by ring),
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [mapS (A ◁ shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)))
        (p + (q + (r - 1 + 1))) (p + q + (r - 1 + 1)) (by ring),
      mapS (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
        (p + (q + (r - 1 + 1))) (p + q + (r - 1 + 1)) (by ring)]
  have hnat := tateδ_shiftDown_assoc_right_naturality A B C (p + (q + (r - 1)))
  have hInv :
      (tateCohomologyFunctor ((p + (q + (r - 1))) + 1)).map
            (shiftDownMap (α_ A B C).inv) ≫
          (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
            (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) (p + (q + (r - 1)))).inv
        = (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G))
            (fun n => isZero_tateCohomology_ind_full (A ⊗ (B ⊗ C)) n) (p + (q + (r - 1)))).inv ≫
          (tateCohomologyFunctor (p + (q + (r - 1)))).map (α_ A B C).inv := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hnat
  have jinvS : ∀ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
      (hac : ∀ n, IsZero (tateCohomology S.X₂ n)) (m n : ℤ) (e : m = n) (s : ℤ)
      (h1 : tateCohomology S.X₁ s = tateCohomology S.X₁ (n + 1))
      (h2 : tateCohomology S.X₁ s = tateCohomology S.X₁ (m + 1)),
      eqToHom h1 ≫ (tateδIsoOfAcyclicMiddle hS hac n).inv
        = eqToHom h2 ≫ (tateδIsoOfAcyclicMiddle hS hac m).inv ≫
          eqToHom (congrArg (tateCohomology S.X₃) e) := by
    intro S hS hac m n e s h1 h2; subst e; simp
  rw [← reassoc_of% hInv]
  rw [inv_eqToHom, inv_eqToHom]
  rw [mapS (shiftDownMap (α_ A B C).inv) (p + (q + (r - 1 + 1))) (p + q + (r - 1 + 1)) (by ring),
      mapS (shiftDownMap (α_ A B C).inv) (p + (q + (r - 1 + 1))) ((p + (q + (r - 1))) + 1)
        (by ring)]
  rw [jinvS (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
      (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n)
      (p + (q + (r - 1))) (p + q + (r - 1)) (by ring) (p + q + (r - 1 + 1))
      (by rw [show (p + q + (r - 1 + 1) : ℤ) = (p + q + (r - 1)) + 1 by ring])
      (by rw [show (p + q + (r - 1 + 1) : ℤ) = (p + (q + (r - 1))) + 1 by ring])]
  -- The `jinvS` cast lands on `(shiftDownShortComplex ((A⊗B)⊗C)).X₃`; without the
  -- reducibility hack that junction is closed explicitly via the seam simp lemma
  -- `TransportApi.shiftDownShortComplex_X₃` (`.X₃ = (A⊗B)⊗C`), so the trailing
  -- `eqToHom` endpoints match and `eqToHom_trans` collapses the composite.
  simp only [← Category.assoc, shiftDownShortComplex_X₃, eqToHom_trans]


open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Seam-typed twin of `tateCup_shift_right_down_core_rhs`**
(`cup-12-5-4-2-2-2-2-1-2-2`, seam form).  Byte-faithful-equivalent statement of
the RHS combine core, but with every short-complex junction owned by the sealed
seam symbols: the raw `(tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact
_) _ n).inv` are carried as `inv (tateShiftDownδ _ n)` (clean codomain
`Ĥ _ n`, so no `.X₃` junction) and every degree `eqToHom` as `tateDegCast`.
Consequently a downstream `rw` against this lemma matches at `instances`
transparency and never `whnf`s a junction into `shiftDown` (that is the whole
purpose of the twin: it lets the RHS assembly `tateCup_shift_right_down_rhs`
become seam-keyed, per SlotB's `isTateCupAssoc_shift_mid_down_core_seam`
template).  Same mathematical content as the byte-faithful public lemma; no
added hypotheses.

Proof: instantiate the byte-faithful public lemma and bridge its two iso-invs to
the seam `inv (tateShiftDownδ _ _)` form (`tateδIsoOfAcyclicMiddle = asIso ∘
tateShiftDownδ` via `Iso.ext` on the `.hom` = `tateShiftDownδ_eq`, then
`asIso_inv`); the remaining degree casts coincide with the seam `tateDegCast`s up
to `eqToHom` proof-irrelevance (`tateDegCast_eq_eqToHom` / `inv_eqToHom`).  All
bridges are single-junction `rfl`/`Iso.ext` steps, so no `[local reducible]` hack
and no `>400000` override is needed. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (down), RHS bridge (seam)
private theorem tateCup_shift_right_down_core_rhs_seam (p q r : ℤ) (A B C : Rep k G) :
    (((α_ (tateCohomology A p)
            (tateCohomology B q)
            (tateCohomology (CFT.Foundations.shiftDown C) ((r - 1) + 1))).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B (CFT.Foundations.shiftDown C)
            (B ⊗ CFT.Foundations.shiftDown C : Rep k G)
            (𝟙 (B ⊗ CFT.Foundations.shiftDown C : Rep k G)) q ((r - 1) + 1)) ≫
        tateCup A (B ⊗ CFT.Foundations.shiftDown C : Rep k G)
          (A ⊗ (B ⊗ CFT.Foundations.shiftDown C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ CFT.Foundations.shiftDown C) : Rep k G)) p (q + ((r - 1) + 1)) ≫
        (tateCohomologyFunctor (p + (q + ((r - 1) + 1)))).map
          (α_ A B (CFT.Foundations.shiftDown C)).inv ≫
        tateDegCast ((A ⊗ B) ⊗ CFT.Foundations.shiftDown C : Rep k G)
          (show (p + (q + ((r - 1) + 1)) : ℤ) = (p + q) + ((r - 1) + 1) by ring)) ≫
      ((tateCohomologyFunctor ((p + q) + ((r - 1) + 1))).map
          (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
        tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (show ((p + q) + ((r - 1) + 1) : ℤ) = ((p + q) + (r - 1)) + 1 by ring) ≫
        inv (tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) ((p + q) + (r - 1)))))
      = ((α_ (tateCohomology A p)
              (tateCohomology B q)
              (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup B (shiftDown C) (shiftDown (B ⊗ C : Rep k G))
              (shiftDownPairingRight B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G))) q ((r - 1) + 1)) ≫
          tateCup A (shiftDown (B ⊗ C : Rep k G)) (shiftDown (A ⊗ (B ⊗ C) : Rep k G))
            (shiftDownPairingRight A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + ((r - 1) + 1)) ≫
          tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
            (show (p + (q + ((r - 1) + 1)) : ℤ) = (p + (q + (r - 1))) + 1 by ring) ≫
          inv (tateShiftDownδ (A ⊗ (B ⊗ C) : Rep k G) (p + (q + (r - 1)))) ≫
          (tateCohomologyFunctor (p + (q + (r - 1)))).map (α_ A B C).inv ≫
          tateDegCast ((A ⊗ B) ⊗ C : Rep k G)
            (show (p + (q + (r - 1)) : ℤ) = (p + q) + (r - 1) by ring)) := by
  have h := tateCup_shift_right_down_core_rhs p q r A B C
  -- Bridge each raw `tateδIsoOfAcyclicMiddle _ _ n .inv` to the seam `inv (tateShiftDownδ _ n)`.
  have key : ∀ (X : Rep k G)
      (hac : ∀ n, IsZero (tateCohomology
        (CFT.Foundations.shiftDownShortComplex X).X₂ n)) (n : ℤ),
      (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact X) hac n).inv
        = inv (tateShiftDownδ X n) := by
    intro X hac n
    have e : tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact X) hac n
        = CategoryTheory.asIso (tateShiftDownδ X n) := by
      apply CategoryTheory.Iso.ext
      rw [tateδIsoOfAcyclicMiddle, CategoryTheory.asIso_hom, CategoryTheory.asIso_hom,
        tateShiftDownδ_eq]
    rw [e, CategoryTheory.asIso_inv]
  rw [key, key] at h
  -- The remaining degree bookkeeping: seam `tateDegCast` vs raw `eqToHom` / `inv (eqToHom)`.
  simp only [CategoryTheory.inv_eqToHom] at h
  simp only [tateDegCast_eq_eqToHom]
  exact h

end ShiftRightDownCoreHelper

section ShiftRightDownRHSAssembly
-- Seam-form RHS assembly (elab-api-m5-1-3-2).  The `.X₁`/`.X₃` ↔ `shiftDown _`/`_`
-- junction defeqs are owned by the sealed seam symbols (`tateShiftDownδ`,
-- `tateDegCast`), so the genuine assembly work is done once in the fully seam-typed
-- private twin `tateCup_shift_right_down_rhs_seam` below (its statement mentions only
-- clean `shiftDown _` objects plus the seam symbols, never `.X₁`/`.X₃`); the
-- byte-faithful public lemma is then derived from it by unfolding the seam symbols.
-- Because every symbol is `@[irreducible]` seam form, the four assembly rewrites match
-- at `instances` transparency without any `whnf` into `shiftDown`, so the prohibited
-- `[local reducible] shiftDown shiftDownShortComplex` hack is REMOVED and the former
-- 4M override is GONE (assembled over the seam substrate at the default budget).

-- `isIso_tateShiftDownδ` (SlotA:74) is a `theorem`, not an `instance`; register it
-- locally so the leading seam `E = 𝟙 ⊗ₘ tateShiftDownδ C (r-1)` and the trailing
-- `inv (tateShiftDownδ ((A⊗B)⊗C) _)` synthesise `IsIso` (via `tensor_isIso`) without a
-- nested-tensor re-derivation of the acyclicity.

-- Seal `tateDegCast` locally too (ELABORATION.md technique 1/12): it is a semireducible
-- wrapper over `eqToHom (congrArg (tateCohomology _) _)`, so during `rw`/`simp`
-- `kabstract`/`isDefEq` searches over the (large) assembly goal every `tateDegCast`
-- node is `whnf`'d back to the raw `eqToHom` cast — the dominant heartbeat cost.  Sealed,
-- the searches match it syntactically and the whole assembly fits the default-ish budget.
-- The `_eq_eqToHom`/`_trans`/`_refl` rewrites used below are already-proven lemmas, so
-- they still fire against the sealed symbol.

-- Seal `tateCup` locally for the same reason: the final sign/`smul` bookkeeping
-- (`hsign`/`one_smul`) `kabstract`s a scalar pattern over the whole assembly goal, and
-- with `tateCup` semireducible every cup node would be `whnf`'d while head-comparing
-- against the `k`-valued pattern.  The cup lemmas used above match its head
-- syntactically, so sealing it does not affect them.

-- Twin-only sub-section: seal the object constructor `shiftDown` locally *for the twin
-- alone* (it must stay semireducible for the public derivation below, which unfolds the
-- seam symbols back to raw `eqToHom (congrArg (tateCohomology (shiftDown _)) _)` forms).
-- The final reconciliation inside the twin compares the two independently-assembled
-- morphism cores (LHS core vs the triple-scalar RHS core); they are defeq and print
-- byte-identically even under `pp.explicit`/`pp.deepTerms`, but the underlying `Expr`s
-- differ in junction provenance, so the closing `isDefEq` `whnf`s every nested-tensor
-- `shiftDown ((A ⊗ B) ⊗ C)` (co)domain at `instances` transparency — the dominant
-- heartbeat cost (ELABORATION.md technique 12/13, MEASURED to blow the 800000 budget
-- precisely at that comparison).  With `shiftDown` irreducible the comparison stops at
-- its arguments (syntactically equal here), no `whnf` into `ShortComplex`/`Ind_G`
-- junctions is needed, and the twin fits the ≤800000 cap.  The seam rewrites key on this
-- symbol's head syntactically, so sealing it does not disturb the assembly.
section ShiftRightDownRHSAssemblyTwin

-- Budget: the seam assembly stays under the ≤800000 cap the parent task specifies (the
-- former 4M override + reducibility hack are gone).  The residual cost is the
-- `instances`-transparency type-check of the six-object seam RHS chain
-- (ELABORATION.md nested-tensor whnf, technique 13); no transport-API lemma removes
-- the intrinsic assoc-chain match, so this is the minimal viable budget here.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Seam-typed twin of `tateCup_shift_right_down_rhs`** (`cup-12-5-4-2-2-2-2`, seam
form).  Byte-faithful-equivalent statement of the RHS reconciliation crux, with every
short-complex junction owned by the sealed seam symbols: the leading connecting map
`E := 𝟙 ⊗ₘ tateShiftDownδ C (r-1)` and the trailing
`(tateδIsoOfAcyclicMiddle …).inv` carried as `inv (tateShiftDownδ ((A⊗B)⊗C) _)`, and
every degree `eqToHom`/`inv eqToHom` carried as `tateDegCast`.  Consequently the
assembly rewrites (`hFold`, `hih`, `tateCup_shift_right_down_core_rhs_seam`,
`isTateCupAssoc_shift_right_down_rhs_seam`) all match at `instances` transparency, with
no reducibility hack and no `>400000` override.  Same mathematical content as the
byte-faithful public lemma; `ih` is the ambient induction hypothesis, not an added
mathematical hypothesis. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C shift (down), RHS (seam)
private theorem tateCup_shift_right_down_rhs_seam (A B C : Rep k G) (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r) :
    inv (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (tateShiftDownδ C (r - 1))) ≫
      (α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology C (r - 1))).hom ≫
        (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1))) ≫
          tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + (r - 1)) ≫
            (tateCohomologyFunctor (p + (q + (r - 1)))).map (α_ A B C).inv ≫
              tateDegCast ((A ⊗ B) ⊗ C : Rep k G)
                (show (p + (q + (r - 1)) : ℤ) = (p + q) + (r - 1) by ring)
      = ((-1 : k) ^ (p + q).natAbs) •
        ((MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) p q)
            (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1)))) ≫
          tateCup (A ⊗ B) (shiftDown C) (shiftDown ((A ⊗ B) ⊗ C))
              (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (p + q)
                ((r - 1) + 1) ≫
            tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
                (show ((p + q) + ((r - 1) + 1) : ℤ) = ((p + q) + (r - 1)) + 1 by ring) ≫
              inv (tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) ((p + q) + (r - 1)))) := by
  -- Seam ingredient lemmas (junctions owned by seam symbols).
  have hRHS := isTateCupAssoc_shift_right_down_rhs_seam (k := k) (G := G) A B C p q r
  have hCore := tateCup_shift_right_down_core_rhs_seam (k := k) (G := G) p q r A B C
  -- Outer functorial fold of the `shiftDown`-pairing outer cup into the canonical
  -- `𝟙`-pairing cup followed by `map (shiftDownPairingRight …)`.
  have hFold :
      tateCup (A ⊗ B) (shiftDown C) (shiftDown ((A ⊗ B) ⊗ C))
          (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) ((r - 1) + 1)
        = tateCup (A ⊗ B) (shiftDown C) ((A ⊗ B) ⊗ shiftDown C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ shiftDown C : Rep k G)) (p + q) ((r - 1) + 1) ≫
          (tateCohomologyFunctor ((p + q) + ((r - 1) + 1))).map
            (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) := by
    have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 (A ⊗ B))
      (𝟙 (shiftDown C)) (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
      (𝟙 ((A ⊗ B) ⊗ shiftDown C : Rep k G))
      (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
      (by rw [MonoidalCategory.id_tensorHom_id]) (p + q) ((r - 1) + 1)
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id,
      Category.id_comp] at h
    exact h
  -- `ih A B (shiftDown C)` at slot-C degree `(r-1)+1` (cast from `r`); tail carried as
  -- `tateDegCast` (not raw `eqToHom`) so it matches `hCore`'s seam LHS.
  have hih :
      MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
            (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1))) ≫
          tateCup (A ⊗ B) (shiftDown C) ((A ⊗ B) ⊗ shiftDown C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ shiftDown C : Rep k G)) (p + q) ((r - 1) + 1)
        = (α_ (tateCohomology A p)
              (tateCohomology B q)
              (tateCohomology (shiftDown C) ((r - 1) + 1))).hom ≫
            MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (tateCup B (shiftDown C) (B ⊗ shiftDown C : Rep k G)
                (𝟙 (B ⊗ shiftDown C : Rep k G)) q ((r - 1) + 1)) ≫
            tateCup A (B ⊗ shiftDown C : Rep k G) (A ⊗ (B ⊗ shiftDown C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ shiftDown C) : Rep k G)) p (q + ((r - 1) + 1)) ≫
            (tateCohomologyFunctor (p + (q + ((r - 1) + 1)))).map
              (α_ A B (shiftDown C)).inv ≫
            tateDegCast ((A ⊗ B) ⊗ shiftDown C : Rep k G)
              (show (p + (q + ((r - 1) + 1)) : ℤ) = (p + q) + ((r - 1) + 1) by ring) := by
    have e : r - 1 + 1 = r := by ring
    have key := (isTateCupAssoc_iff (k := k) (G := G) A B (shiftDown C) p q r).1
      (ih A B (shiftDown C))
    rw [← e] at key
    rw [tateDegCast_eq_eqToHom]
    exact key
  have npa : ∀ a b : ℤ, ((-1 : k) ^ (a + b).natAbs)
      = ((-1 : k) ^ a.natAbs) * ((-1 : k) ^ b.natAbs) := by
    intro a b
    rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
    · rw [(Int.natAbs_even.mpr ha).neg_one_pow, (Int.natAbs_even.mpr hb).neg_one_pow,
        (Int.natAbs_even.mpr (ha.add hb)).neg_one_pow]; ring
    · rw [(Int.natAbs_even.mpr ha).neg_one_pow, (Int.natAbs_odd.mpr hb).neg_one_pow,
        (Int.natAbs_odd.mpr (ha.add_odd hb)).neg_one_pow]; ring
    · rw [(Int.natAbs_odd.mpr ha).neg_one_pow, (Int.natAbs_even.mpr hb).neg_one_pow,
        (Int.natAbs_odd.mpr (ha.add_even hb)).neg_one_pow]; ring
    · rw [(Int.natAbs_odd.mpr ha).neg_one_pow, (Int.natAbs_odd.mpr hb).neg_one_pow,
        (Int.natAbs_even.mpr (ha.add_odd hb)).neg_one_pow]; ring
  simp only [Category.assoc] at hCore
  refine (IsIso.inv_comp_eq _).mpr ?_
  rw [Linear.comp_smul]
  rw [reassoc_of% hFold, reassoc_of% hih, hCore, reassoc_of% hRHS]
  simp only [Linear.smul_comp, Category.assoc]
  -- Collapse the two adjacent inverse `tateDegCast`s (`h1 ≫ h1.symm = refl`) sitting
  -- between `tateShiftDownδ` and its inverse, then cancel `tateShiftDownδ ≫ inv`.  Proved
  -- once as `hcanc` (with `slice` for the middle cast pair, which `simp`/`rw` cannot key
  -- on in a right-associated goal), applied to the goal in reassoc form.
  have hcanc : tateShiftDownδ (A ⊗ (B ⊗ C) : Rep k G) (p + (q + (r - 1))) ≫
        tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (show ((p + (q + (r - 1))) + 1 : ℤ) = p + (q + ((r - 1) + 1)) by ring) ≫
        tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (show (p + (q + ((r - 1) + 1)) : ℤ) = (p + (q + (r - 1))) + 1 by ring) ≫
        inv (tateShiftDownδ (A ⊗ (B ⊗ C) : Rep k G) (p + (q + (r - 1))))
      = 𝟙 (tateCohomology (A ⊗ (B ⊗ C) : Rep k G) (p + (q + (r - 1)))) := by
    slice_lhs 2 3 => rw [tateDegCast_trans, tateDegCast_refl]
    rw [Category.id_comp, IsIso.hom_inv_id]
  rw [reassoc_of% hcanc]
  -- Signs collapse to `1`.  `hsign` is proved on small scalar terms only.
  have hsign : (-1 : k) ^ (p + q).natAbs * (-1 : k) ^ q.natAbs * (-1 : k) ^ p.natAbs = 1 := by
    rw [npa p q]
    have hp : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hq : ((-1 : k) ^ q.natAbs) * ((-1 : k) ^ q.natAbs) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : k) ^ p.natAbs * (-1 : k) ^ q.natAbs)
            * (-1 : k) ^ q.natAbs * (-1 : k) ^ p.natAbs
          = ((-1 : k) ^ p.natAbs * (-1 : k) ^ p.natAbs)
            * ((-1 : k) ^ q.natAbs * (-1 : k) ^ q.natAbs) := by ring
        _ = 1 := by rw [hp, hq, mul_one]
  -- At this point (verified with full `pp.explicit`/`pp.deepTerms` tracing) the LHS and the
  -- triple-scalar-prefixed RHS morphism cores print BYTE-IDENTICALLY (~188k chars each even
  -- under `pp.explicit`/`pp.deepTerms`) yet are only *defeq* (differing junction provenance),
  -- so the closing `isDefEq` `whnf`s the nested-tensor `shiftDown` (co)domains — the reason
  -- `shiftDown` is sealed `[local irreducible]` in this sub-section.  Additionally, do the
  -- sign collapse without `kabstract`-scanning the ~200k-node core `M`: prove it once on a
  -- GENERIC atom `f` (a tiny term) and apply it, so the only contact with `M` is the single
  -- unification `?f := M` (the sole isDefEq, now cheap with `shiftDown` sealed).
  have collapse : ∀ {X Y : ModuleCat k} (f : X ⟶ Y),
      ((-1 : k) ^ (p + q).natAbs) • ((-1 : k) ^ q.natAbs) • ((-1 : k) ^ p.natAbs) • f = f := by
    intro X Y f
    rw [smul_smul, smul_smul, hsign, one_smul]
  exact (collapse _).symm

end ShiftRightDownRHSAssemblyTwin

-- Budget: the public derivation is a cheap seam-symbol unfold of the twin, but the
-- byte-faithful statement's six-object assoc chain still type-checks at `instances`
-- transparency (ELABORATION.md nested-tensor whnf); ≤800000 as the parent task requires.
-- p15-finite-refactor-2-3: after the [Fintype G]->[Finite G] migration, `tateCohomology`
-- unfolds through a `letI := Fintype.ofFinite G` (Foundations root), so the final `exact h`
-- defeq now `whnf`s the nested-tensor carrier THROUGH `Fintype.ofFinite` (the sum-reduction
-- driver of ELABORATION.md anti-pattern C), timing out even at 800000. Sealing
-- `Fintype.ofFinite` `[local irreducible]` for this crux restores the old opaque-`[Fintype G]`
-- behaviour: both sides carry the SAME `Fintype.ofFinite G` term, so proof irrelevance /
-- syntactic match closes the defeq without reducing the enumeration.
-- MEASURED (hygiene-heartbeats-27-2): fails at 600000 (`isDefEq` timeout), passes at
-- 800000. This crux reduces the entire shift-down RHS across the `map ≫ tateδ` shifted
-- pairing seam; the residual `isDefEq` over the reconciled nested-tensor route is not
-- covered by TRANSPORT-API.md (seam-δ owns the rewrite, not this defeq).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS reconciliation helper for the slot-`C` shift-down step** (crux,
`cup-12-5-4-2-2-2-2`). Reduces the *entire* right-hand side of
`isTateCupAssoc_shift_right_down`'s post-cancellation goal — the `inv E`-prefixed
associator/inner-cup/outer-cup/associator-functor chain (`E := 𝟙 ⊗ₘ δ_C`) — to
the SAME normal form `(-1)^{p+q} • ((cup_AB ⊗ₘ 𝟙) ≫ S_O ≫ e⁻¹ ≫ J⁻¹)` produced by
the LHS helper `tateCup_shift_right_down_lhs`, so the two together close the
assembly (`cup-12-5-4-2-2-3`). The `ih` argument is the genuine inductive
hypothesis of the slot-`C` shift step (associativity in bidegree `(p,q,r)` for
all modules), consumed at `A B (shiftDown C)`; it is *not* an added mathematical
hypothesis but the ambient IH of the induction that `isTateCupAssoc_shift_right_down`
supplies.

Route (recon, ingredients confirmed present): use
`tateCup_shift_right_down_rhs_inner` to fold the inner cup + associator prefix,
substitute `ih A B (shiftDown C)`, fold the non-canonical inner cup via
`IsTateCup.functorial`, and reconcile the two bracketings
`shiftDown ((A⊗B)⊗C)` vs `shiftDown (A⊗(B⊗C))` through
`shiftDown_assoc_right_square A B C` (fed via `functorial` on
`shiftDownShortComplexMap (α_ A B C).inv`) combined with
`Foundations.tateδ_naturality`; signs `(-1)^q · (-1)^p = (-1)^{p+q}`. Proof
deferred to `cup-12-5-4-2-2-2-2-1`. -/
theorem tateCup_shift_right_down_rhs (A B C : Rep k G) (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    [IsIso (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1)))]
    :
    inv (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (shiftDownShortComplex_shortExact C) (r - 1))) ≫
      (α_ (tateCohomology A p) (tateCohomology B q)
            (tateCohomology C (r - 1))).hom ≫
        (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q (r - 1))) ≫
          tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + (r - 1)) ≫
            (tateCohomologyFunctor (p + (q + (r - 1)))).map (α_ A B C).inv ≫
              eqToHom (show tateCohomology ((A ⊗ B) ⊗ C) (p + (q + (r - 1)))
                  = tateCohomology ((A ⊗ B) ⊗ C) ((p + q) + (r - 1)) from by
                rw [show (p + (q + (r - 1)) : ℤ) = (p + q) + (r - 1) by ring])
      = ((-1 : k) ^ (p + q).natAbs) •
        ((MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) p q)
            (𝟙 (tateCohomology (shiftDown C) ((r - 1) + 1)))) ≫
          tateCup (A ⊗ B) (shiftDown C) (shiftDown ((A ⊗ B) ⊗ C))
              (shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (p + q)
                ((r - 1) + 1) ≫
            inv (eqToHom (show tateCohomology (shiftDown ((A ⊗ B) ⊗ C))
                  (((p + q) + (r - 1)) + 1)
                = tateCohomology (shiftDown ((A ⊗ B) ⊗ C)) ((p + q) + ((r - 1) + 1)) from by
                rw [show (((p + q) + (r - 1)) + 1 : ℤ) = (p + q) + ((r - 1) + 1) by ring])) ≫
              (tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
                (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q)
                  + (r - 1))).inv) := by
  -- Derive the byte-faithful public statement from the seam twin by unfolding the
  -- seam symbols to their raw `tateδ`/`eqToHom` forms; the twin carries the whole
  -- argument at `instances` transparency, so no reducibility hack is needed here.
  have h := tateCup_shift_right_down_rhs_seam (k := k) (G := G) A B C p q r ih
  -- `IsIso` for the raw trailing connecting map, so `simp [tateShiftDownδ_eq]` can
  -- rewrite `inv (tateShiftDownδ …)` under `inv` to `inv (tateδ …)`.
  have hδo : IsIso (TateCohomology.δ
      (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) ((p + q) + (r - 1))) :=
    isIso_tateδ_of_acyclic_middle (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C))
      (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))
  -- Bridge the acyclic-middle iso inverse (public form) to the raw `inv (tateδ …)`
  -- (which `h` carries after unfolding `inv (tateShiftDownδ …)`).
  have keyraw : (tateδIsoOfAcyclicMiddle
        (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
        (fun n => isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C) n) ((p + q) + (r - 1))).inv
      = inv (TateCohomology.δ
          (shiftDownShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) ((p + q) + (r - 1))) := by
    simp only [tateδIsoOfAcyclicMiddle, CategoryTheory.asIso_inv]
  simp only [tateShiftDownδ_eq, tateDegCast_eq_eqToHom] at h
  rw [keyraw, CategoryTheory.inv_eqToHom]
  exact h

end ShiftRightDownRHSAssembly

/-- **Third-slot (`C`) dimension-shift step, downward** (`cup:tate`
associativity, slot `C`). If the associativity identity holds for *all* modules in
bidegree `(p, q, r)`, then it holds for all modules in bidegree `(p, q, r - 1)`.

Proof: dual to `isTateCupAssoc_shift_right_up`, using instead the shift-down short
exact sequence `0 → shiftDown C → Ind_G(C) → C → 0`
(`Foundations.shiftDownShortComplex`), whose middle term is again Tate-acyclic, so
`tateδ` is an isomorphism `Ĥ^{r-1}(C) ≅ Ĥ^r(shiftDown C)`; the same two
`delta_right` transports (outer and inner cup) move the `(p, q, r)` identity down
to `(p, q, r - 1)` via the `shiftDown*` pairings from `cup-12-3-2`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot C dimension shift (down)
theorem isTateCupAssoc_shift_right_down (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) : IsTateCupAssoc (k := k) (G := G) A B C p q (r - 1) := by
  -- Shift-down SES `0 → shiftDown C → Ind_G C → C → 0`; middle Tate-acyclic, so
  -- `δ_C := tateδ hSC (r-1) : Ĥ^{r-1}(C) ≅ Ĥ^r(shiftDown C)` is an iso (note the
  -- orientation: original `C` → shifted `shiftDown C`, opposite to the shift-up
  -- sibling).
  have hδC : IsIso (TateCohomology.δ
      (CFT.Foundations.shiftDownShortComplex_shortExact C) (r - 1)) :=
    isIso_tateδ_of_acyclic_middle (CFT.Foundations.shiftDownShortComplex_shortExact C)
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full C n) (r - 1)
  -- `E := 𝟙_{ĤᵖA ⊗ ĤᵍB} ⊗ δ_C` is an iso, so we may cancel its inverse on the
  -- domain `(ĤᵖA ⊗ ĤᵍB) ⊗ Ĥ^{r-1}(C)`, reducing the `(p,q,r-1)` goal to an
  -- equation over the `shiftDown C` triple tensor `(ĤᵖA ⊗ ĤᵍB) ⊗ Ĥ^r(shiftDown C)`.
  have : IsIso (MonoidalCategory.tensorHom
      (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
      (TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact C) (r - 1))) := by
    rw [MonoidalCategory.id_tensorHom]; infer_instance
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (inv (MonoidalCategory.tensorHom
      (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
      (TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact C) (r - 1))))).1 ?_
  -- REMAINING (see task `cup-12-5-4-2-2` notes): push `E` (equivalently its inverse)
  -- into each side and reconcile with `ih A B (shiftDown C)` via the reusable
  -- transports and the associator ladder square (dual to the still-open shift-up
  -- sibling `cup-12-5-4-1`):
  --  * OUTER cup `(A⊗B) ⌣ C`: `tateCup_shiftDown_delta_right (A⊗B) C ((A⊗B)⊗C)`
  --    `(𝟙 _) (p+q) (r-1)` (sign `(-1)^{p+q}`), landing the emitted target pairing
  --    on the RHS of `shiftDown_assoc_right_square`.
  --  * INNER cup `B ⌣ C`: `tateCup_shiftDown_delta_right B C (B⊗C) (𝟙 _) q (r-1)`
  --    (sign `(-1)^q`), whiskered by `A`, giving the whiskered factor of that
  --    square's LHS.
  --  * Bridge `ih A B (shiftDown C)`'s `(α_ A B (shiftDown C)).inv` functor term to
  --    `(α_ A B C).inv` via `Foundations.tateδ_naturality (shiftDownShortComplexMap`
  --    `(α_ A B C).inv)` and `shiftDown_assoc_right_square` (through `functorial`),
  --    the `(-1)^p` A-slot difference absorbing the sign mismatch; then cancel the
  --    target `tateδ (shiftDownSES ((A⊗B)⊗C))` iso, minding eqToHom bookkeeping
  --    `((p+q)+(r-1)+1 = (p+q)+r`, `p+(q+(r-1)) = (p+q)+(r-1)`).
  -- Assembly (cup-12-5-4-2-2-3): both sides of the post-cancellation goal reduce
  -- to the SAME normal form via the LHS/RHS helper lemmas.  We combine them in
  -- term mode (`Eq.trans`) rather than by `rw`: the `tateδ` domain type mentions
  -- `(shiftDownShortComplex C).X₃` which is only *definitionally* `C`, so a
  -- `rw`-motive over the composite is not type-correct under `instances`
  -- transparency, whereas `exact` checks the full equation up to defeq.
  exact (tateCup_shift_right_down_lhs A B C p q r).trans
    (tateCup_shift_right_down_rhs A B C p q r ih).symm

/-! ## Two-sided `δ`-compatibility in all Tate degrees (`cup:delta-both-tate`) -/

/-- **Two-sided `δ`-compatibility for an annihilating pairing, all Tate degrees**
(`cup:delta-both-tate`(a)). Let `0 → A′ → A → A″ → 0` (`SA`) and
`0 → B′ → B → B″ → 0` (`SB`) be short exact sequences of `G`-modules and let
`φ : A ⊗ B ⟶ C` be a pairing annihilating `A′ ⊗ B′` (`hann`), so that it induces
pairings `A″ ⊗ B′ ⟶ C` (`φ_left`, characterised by `hleft`) and
`A′ ⊗ B″ ⟶ C` (`φ_right`, characterised by `hright`). Then for **every**
`p, q ∈ ℤ`, on `α ∈ Ĥᵖ(G, A″)` and `β ∈ Ĥᵍ(G, B″)` (blueprint's `β ∈ Ĥ^{q-1}`
with its degree renamed to `q` here, so `δβ ∈ Ĥ^{q+1}`),
`(δα) ∪ β + (-1)ᵖ α ∪ (δβ) = 0` in `Ĥ^{p+q+1}(G, C)`, the target `C` held fixed
on both summands, with `δ = TateCohomology.δ`.

The first summand pairs `δα ∈ Ĥ^{p+1}(A′)` with `β ∈ Ĥᵍ(B″)` via `φ_right`
(landing in `Ĥ^{(p+1)+q}C`, transported to `Ĥ^{p+(q+1)}C` by `eqToHom`); the
second pairs `α ∈ Ĥᵖ(A″)` with `δβ ∈ Ĥ^{q+1}(B′)` via `φ_left`. The sign
`(-1)ᵖ` is the `Linear k` scalar action (`(-1 : k) ^ p.natAbs`, whose parity is
that of `p`). No hypotheses beyond those of the blueprint are added. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a)
theorem tateCup_delta_both
    {SA SB : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSB : SB.ShortExact)
    (C : Rep k G)
    (φ : SA.X₂ ⊗ SB.X₂ ⟶ C)
    (φ_left : SA.X₃ ⊗ SB.X₁ ⟶ C)
    (φ_right : SA.X₁ ⊗ SB.X₃ ⟶ C)
    (hann : MonoidalCategory.tensorHom SA.f SB.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 SA.X₂) SB.f ≫ φ =
      MonoidalCategory.tensorHom SA.g (𝟙 SB.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom SA.f (𝟙 SB.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 SA.X₁) SB.g ≫ φ_right)
    (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
          (𝟙 (tateCohomology SB.X₃ q)) ≫
        tateCup SA.X₁ SB.X₃ C φ_right (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      + ((-1 : k) ^ p.natAbs) •
          (MonoidalCategory.tensorHom (𝟙 (tateCohomology SA.X₃ p))
              (TateCohomology.δ hSB q) ≫
            tateCup SA.X₃ SB.X₁ C φ_left p (q + 1))
      = 0 := by
  -- Transport from the concrete-family chain-level core
  -- `tateCupOfDiagonal_delta_both` (cup-14-1-1) along the uniqueness identity
  -- `tateCup = tateCupOfDiagonal D`.
  obtain ⟨D⟩ := exists_diagonalApprox (k := k) (H := G)
  have hEq : tateCup (k := k) (G := G) = tateCupOfDiagonal D :=
    (exists_unique_isTateCup (k := k) (G := G)).unique tateCup_isTateCup
      { functorial := tateCupOfDiagonal_functorial D
        degree_zero := tateCupOfDiagonal_degree_zero D
        delta_left := tateCupOfDiagonal_delta_left D
        delta_right := tateCupOfDiagonal_delta_right D }
  rw [hEq]
  exact tateCupOfDiagonal_delta_both D hSA hSB C φ φ_left φ_right hann hleft hright p q

/-! ### Clause (b): the evaluation pairing and its dual short exact sequence -/

/-- The **evaluation pairing** `Hom(A, C) ⊗ A ⟶ C` in `Rep k G`, using the internal
Hom `(Rep.ihom A).obj C = (ihom A).obj C` and the counit `ihom.ev A` of the
tensor–hom adjunction, precomposed with the braiding so that the internal-hom factor
comes first. This is the pairing `Hom(A, C) × A → C` of `cup:delta-both-tate`(b). -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): evaluation pairing `Hom(A,C)×A→C`
noncomputable def evalPairing (A C : Rep k G) : (ihom A).obj C ⊗ A ⟶ C :=
  (β_ _ _).hom ≫ (ihom.ev A).app C

-- `omit [Finite G]`: the identity holds for an arbitrary group, and consumers apply it
-- over the (possibly infinite) profinite group `G` as well as over finite layers `G ⧸ V`.
omit [Finite G] in
/-- **Evaluation pairing on a pure tensor** (`cup:delta-both-tate`(b)): the
underlying map of the evaluation pairing `Hom(A,B) ⊗ A ⟶ B` sends `f ⊗ₜ a` to
`f a`, the internal-hom evaluation. Unfolds `evalPairing` (braiding followed by
the monoidal-closed counit `ihom.ev A`) to the raw application.

Stated over a general commutative ring `k` **on purpose**: at the concrete ring
`ℤ` the internal-hom carrier `↑((Rep.ihom A).obj B)` triggers the well-known
`ModuleCat ℤ`-linear diamond (`AddCommGroup.toIntModule` vs the
`ModuleCat.isModule`/`hV2` instance the tensor object was built with), so a
standalone `⊗ₜ` pure-tensor statement of the same lemma does **not** elaborate at
`k = ℤ`. Consumers apply it at `k := ℤ` to tensor factors produced inside a proof
(e.g. by `TensorProduct.ext'`), where the module instances already match and the
diamond does not arise.

Single source of truth for this identity (consumed by `CFT.TateNakayama.Duality`,
`CFT.FiniteReciprocity.NakayamaPairingGroupIso`, and
`CFT.ProfiniteCup.LayerEvalPairingBridge`). -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): evaluation pairing on a pure tensor
lemma evalPairing_hom_tmul (A B : Rep k G) (f : A.V →ₗ[k] B.V) (a : A.V) :
    (evalPairing A B).hom ((f : ((Rep.ihom A).obj B).V) ⊗ₜ a) = f a := by
  -- PORT (port-cup-l15-1): the source's `erw [comp_apply]` is a plain `rw` here; the residual
  -- goal identifies `Rep.ihom` with `ihom` and the braiding/evaluation of `Rep` on a pure tensor,
  -- a Mathlib-side defeq (the statement's `(f : ((Rep.ihom A).obj B).V)` coercion is itself not
  -- type-correct at `.implicit`, so the `comm_apply`/`ihom_ev_app_hom` rewrites cannot fire).
  rw [evalPairing, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rfl

/-- The **contravariant internal-Hom dual** of a short complex `0 → A′ → A → A″ → 0`
(`SA`) with fixed target `C`: the short complex
`0 → Hom(A″, C) → Hom(A, C) → Hom(A′, C) → 0`, i.e.
`(ihom SA.X₃).obj C → (ihom SA.X₂).obj C → (ihom SA.X₁).obj C`, with maps the
precomposition natural transformation `MonoidalClosed.pre` applied to `SA.g` and
`SA.f` (functoriality of `(Rep.ihom -).obj C`). The complex condition `f ≫ g = 0`
follows from `pre` reversing composition (`pre_map`) and `SA.zero`.

The blueprint states the *exactness* of this dual sequence as a **hypothesis** of
clause (b) (`hSD : (dualSC SA C).ShortExact` below); it is not assumed here and is
not silently derived from `ℤ`-freeness, `Ext¹_ℤ(A″, C) = 0`, or divisibility (those
are only the sufficient conditions named in the blueprint remark). -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): dual SES `Hom(A″,C)→Hom(A,C)→Hom(A′,C)`
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — a transparent wrapper, the
-- `ShortComplex` record of the two known maps `(pre SA.g).app C`, `(pre SA.f).app C`.
@[implicit_reducible]
noncomputable def dualSC (SA : ShortComplex (Rep k G)) (C : Rep k G) :
    ShortComplex (Rep k G) where
  X₁ := (ihom SA.X₃).obj C
  X₂ := (ihom SA.X₂).obj C
  X₃ := (ihom SA.X₁).obj C
  f := (pre SA.g).app C
  g := (pre SA.f).app C
  zero := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, SA.zero]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
    simp

omit [Finite G] in
@[simp] lemma dualSC_X₁ (SA : ShortComplex (Rep k G)) (C : Rep k G) :
    (dualSC SA C).X₁ = (ihom SA.X₃).obj C := rfl

omit [Finite G] in
@[simp] lemma dualSC_X₃ (SA : ShortComplex (Rep k G)) (C : Rep k G) :
    (dualSC SA C).X₃ = (ihom SA.X₁).obj C := rfl

omit [Finite G] in
/-- **Naturality of the evaluation pairing along `MonoidalClosed.pre`.** For
`h : X ⟶ Y` in `Rep k G`, precomposing the evaluation pairing `evalPairing Y C`
with `𝟙 ⊗ h` equals precomposing `evalPairing X C` with `(pre h).app C ⊗ 𝟙`.
This is the commuting-square compatibility of `evalPairing` with the maps of the
dual short complex `dualSC`, and is what feeds the `hann`/`hleft`/`hright`
hypotheses of `tateCup_delta_both` in the evaluation-pairing specialization
(`cup:delta-both-tate`(b)). It is braiding-naturality followed by
`MonoidalClosed.id_tensor_pre_app_comp_ev`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): `evalPairing` naturality
theorem evalPairing_pre {X Y : Rep k G} (C : Rep k G) (h : X ⟶ Y) :
    MonoidalCategory.tensorHom (𝟙 ((ihom Y).obj C)) h ≫ evalPairing Y C
      = MonoidalCategory.tensorHom ((MonoidalClosed.pre h).app C) (𝟙 X)
          ≫ evalPairing X C := by
  simp only [evalPairing]
  slice_lhs 1 2 => rw [BraidedCategory.braiding_naturality]
  slice_rhs 1 2 => rw [BraidedCategory.braiding_naturality]
  rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]
  congr 1
  exact (MonoidalClosed.id_tensor_pre_app_comp_ev h C).symm

/-- **Two-sided `δ`-compatibility for the evaluation pairing, all Tate degrees**
(`cup:delta-both-tate`(b)). Let `0 → A′ → A → A″ → 0` (`SA`) be a short exact
sequence of `G`-modules with fixed target `C`, and assume the contravariant dual
sequence `0 → Hom(A″, C) → Hom(A, C) → Hom(A′, C) → 0` (`dualSC SA C`) is again
exact (`hSD` — carried exactly as the blueprint's hypothesis). Applying `tateCup`
to the evaluation pairing `Hom(A, C) ⊗ A ⟶ C`, then for **every** `p, q ∈ ℤ`, on
`α̂ ∈ Ĥᵖ(G, Hom(A′, C)) = Ĥᵖ((dualSC SA C).X₃)` and `α ∈ Ĥᵍ(G, A″)`
(blueprint's `α ∈ Ĥ^{q-1}` with its degree renamed to `q` here),
`(δα̂) ∪ α + (-1)ᵖ α̂ ∪ (δα) = 0` in `Ĥ^{p+q+1}(G, C)`, with the target `C` held
fixed on both summands.

The first-factor connecting map `δ = tateδ hSD` belongs to the **dual** sequence
(`Ĥᵖ(Hom(A′,C)) → Ĥ^{p+1}(Hom(A″,C))`), the second `δ = tateδ hSA` to the original
sequence `SA`. The first summand pairs `δα̂ ∈ Ĥ^{p+1}(Hom(A″,C)) = Ĥ^{p+1}((dualSC
SA C).X₁)` with `α ∈ Ĥᵍ(A″)` via `evalPairing SA.X₃ C` (landing in `Ĥ^{(p+1)+q}C`,
transported to `Ĥ^{p+(q+1)}C` by `eqToHom`); the second pairs `α̂ ∈ Ĥᵖ(Hom(A′,C))`
with `δα ∈ Ĥ^{q+1}(A′)` via `evalPairing SA.X₁ C`. The sign `(-1)ᵖ` is the
`Linear k` scalar action (`(-1 : k) ^ p.natAbs`). This is the specialization of
clause (a) (`tateCup_delta_both`) to `SD := dualSC SA C`, `SB := SA`, the constant
target sequence, and the evaluation pairing; no hypotheses are added beyond the
blueprint. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b)
theorem tateCup_delta_both_eval
    {SA : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (C : Rep k G)
    (hSD : (dualSC SA C).ShortExact) (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSD p)
          (𝟙 (tateCohomology SA.X₃ q)) ≫
        tateCup (dualSC SA C).X₁ SA.X₃ C (evalPairing SA.X₃ C) (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      + ((-1 : k) ^ p.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (dualSC SA C).X₃ p))
              (TateCohomology.δ hSA q) ≫
            tateCup (dualSC SA C).X₃ SA.X₁ C (evalPairing SA.X₁ C) p (q + 1))
      = 0 := by
  -- Specialization of clause (a) (`tateCup_delta_both`) to `SA := dualSC SA C`,
  -- `SB := SA`, the constant target sequence `C`, and the evaluation pairing.
  -- The three commuting-square hypotheses are the naturality of `evalPairing`
  -- along `MonoidalClosed.pre` (`evalPairing_pre`) and the complex identity of
  -- the dual short complex (`(dualSC SA C).zero`); no hypotheses are added.
  refine tateCup_delta_both (SA := dualSC SA C) (SB := SA) hSD hSA C
    (evalPairing SA.X₂ C) (evalPairing SA.X₁ C) (evalPairing SA.X₃ C) ?_ ?_ ?_ p q
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (dualSC SA C).zero
    calc MonoidalCategory.tensorHom (dualSC SA C).f SA.f ≫ evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ evalPairing SA.X₂ C) := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]; simp [dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ evalPairing SA.X₁ C) := by rw [evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁) ≫ evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact evalPairing_pre C SA.f
  · -- hright
    exact (evalPairing_pre C SA.g).symm

/-- **Per-step coupled form of clause (b)**, as consumed by `tn:duality-QZ`: the
rearrangement of `tateCup_delta_both_eval` isolating the first summand,
`(δα̂) ∪ α = (-1)^{p+1} α̂ ∪ (δα)` in `Ĥ^{p+q+1}(G, C)`. One step against a single
sequence `SA` (through its dual for the first factor and directly for the second)
raises the dual factor's degree by one and, read backwards on the plain factor,
lowers the plain factor's degree by one, leaving the target `C` fixed; the step at
first-factor degree `p` contributes the sign `(-1)^{p+1}`. Equivalent to
`tateCup_delta_both_eval` (move the second summand across and use `-(-1)ᵖ =
(-1)^{p+1}`). -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): per-step coupled identity
theorem tateCup_delta_both_eval_step
    {SA : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (C : Rep k G)
    (hSD : (dualSC SA C).ShortExact) (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSD p)
          (𝟙 (tateCohomology SA.X₃ q)) ≫
        tateCup (dualSC SA C).X₁ SA.X₃ C (evalPairing SA.X₃ C) (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      = ((-1 : k) ^ (p + 1).natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (dualSC SA C).X₃ p))
              (TateCohomology.δ hSA q) ≫
            tateCup (dualSC SA C).X₃ SA.X₁ C (evalPairing SA.X₁ C) p (q + 1)) := by
  -- Pure rearrangement of `tateCup_delta_both_eval`: move the second summand
  -- across and use `-(-1)^{p} = (-1)^{p+1}` (opposite parities of `p.natAbs`
  -- and `(p+1).natAbs`).
  have hsign : ((-1 : k) ^ (p + 1).natAbs) = -((-1 : k) ^ p.natAbs) := by
    rcases Int.even_or_odd p with he | ho
    · have h1 : Even p.natAbs := Int.natAbs_even.mpr he
      have h2 : Odd (p + 1).natAbs := Int.natAbs_odd.mpr (Even.add_one he)
      rw [h1.neg_one_pow, h2.neg_one_pow]
    · have h1 : Odd p.natAbs := Int.natAbs_odd.mpr ho
      have h2 : Even (p + 1).natAbs := Int.natAbs_even.mpr (Odd.add_one ho)
      rw [h1.neg_one_pow, h2.neg_one_pow]; ring
  have h := tateCup_delta_both_eval hSA C hSD p q
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h, hsign, neg_smul]

/-- **Accumulated coupled sign for `i` iterations** of clause (b)
(`cup:delta-both-tate`(b)), the sign bookkeeping tracked in `tn:duality-QZ`.
Iterating `tateCup_delta_both_eval_step` `i` times, the step at first-factor
degree `p` contributes `(-1)^{p+1}` (see `tateCup_delta_both_eval_step`), so the
accumulated graded sign over `p = 0, …, i-1` is
`(-1)^{∑_{p=0}^{i-1}(p+1)} = (-1)^{i(i+1)/2}`. This is the pure-arithmetic sign
identity underlying the coupled shift; the full iterated coupled identity across
dimension shifts (with `A` Tate-acyclic, both `δ` isomorphisms) is assembled in
Part 5 (`tn:duality-QZ`), which owns the coupled-shift machinery. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b): accumulated sign `(-1)^{i(i+1)/2}`
theorem tateCup_delta_both_eval_accum_sign (i : ℕ) :
    ((-1 : k) ^ (∑ p ∈ Finset.range i, (p + 1))) = (-1 : k) ^ (i * (i + 1) / 2) := by
  congr 1
  have key : 2 * (∑ p ∈ Finset.range i, (p + 1)) = i * (i + 1) := by
    induction i with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
  omega


open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Reusable second-slot `shiftUp` transport for `tateCup`** (`cup-12-5-3-1`
support). Instantiates `IsTateCup.delta_right` (`tateCup_isTateCup`) at the
second-slot shift-up short exact sequence `0 → B → Ind_G B → shiftUp B → 0`, for
an arbitrary pairing `φ : A ⊗ B ⟶ C`: precomposing the `(p, q+1)` cup with the
second-slot connecting map `𝟙 ⊗ tateδ` equals the `φ`-shifted `(p, q)` cup on
`shiftUp B` postcomposed by the target connecting map `tateδ` (times the sign
`(-1)^p`). This is exactly the `←`-branch computation of
`isTateCup_agree_right_step`, packaged so the associativity assembly can reuse it
for both the inner `A ⌣ B` cup (with `C := A ⊗ B`, `φ := 𝟙`) and the outer
`A ⌣ (B ⊗ C)` cup (with `B := B ⊗ C`, `φ := 𝟙`). No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right); foundations:dim-shift -/
theorem tateCup_shiftUp_delta_right (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (TateCohomology.δ (shiftUpShortComplex_shortExact B) q) ≫
        tateCup A B C φ p (q + 1) =
      ((-1 : k) ^ p.natAbs) •
        (tateCup A (shiftUp B) (shiftUp C) (shiftUpPairingRight A B C φ) p q ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact C) (p + q) ≫
          eqToHom (by
            change tateCohomology C ((p + q) + 1)
              = tateCohomology C (p + (q + 1))
            rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) := by
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A
    (shiftUpShortComplex_shortExact B) (shiftUpShortComplex_shortExact C)
    (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ)
    (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
      shiftUp_ladder_right_f A B C φ)
    (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
      (shiftUp_ladder_right_g A B C φ).symm) p q
  exact hFd.symm

section ShiftUpDeltaSealInd
-- ELABORATION.md technique 12 (seal objects `[local irreducible]`): the statement
-- elaboration of the two shiftUp-δ steps below is dominated by `whnf` unfolding the
-- underlying `Rep.hV1`/`Rep.V`/`Rep.ρ` structure of the induced module `Ind_G` when
-- typechecking the shiftUp (cokernel-of-`shiftUpHom`) composites; sealing `ind`
-- irreducible stops that whnf at the `Ind_G` head. MEASURED (elab-api-m5-1-4): this
-- alone drops `tateCup_shiftUp_delta_left` from ~1.0M to ~0.51M heartbeats and brings
-- `tateCup_assoc_shiftUp_step_mp_rhs` (formerly 1.6M) under the 800000 ceiling, with
-- both statements byte-unchanged.

-- Budget: with `ind` sealed (technique 12) the residual cost is the `Rep.hV1`/`Rep.V`
-- whnf of the cokernel carrier during statement elaboration; measured ~0.51M, so
-- 800000 is the least `2^k·200000` budget with margin (elab-api-m5-1-4).
-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 (`isDefEq` timeout), passes at
-- 600000 (lowered from 800000). Instantiating `IsTateCup.delta_left` at the first-slot
-- `shiftUp` crosses the `shiftUp`/`shiftUpShortComplex.X₃` junction; residual `isDefEq`
-- not covered by TRANSPORT-API.md (seam-δ owns the rewrite, not this defeq).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Reusable first-slot `shiftUp` transport for `tateCup`** (`cup-12-5-3-1`
support). Instantiates `IsTateCup.delta_left` (`tateCup_isTateCup`) at the
first-slot shift-up short exact sequence `0 → A → Ind_G A → shiftUp A → 0`, for an
arbitrary pairing `φ : A ⊗ B ⟶ C`: precomposing the `(p+1, q)` cup with the
first-slot connecting map `tateδ ⊗ 𝟙` equals the `φ`-shifted `(p, q)` cup on
`shiftUp A` postcomposed by the target connecting map `tateδ` (no sign, per
`delta_left`). This is exactly the `←`-branch computation of `isTateCup_step_left`,
packaged so the associativity assembly can reuse it for both the inner `B ⌣ C` cup
(with `A := B`, `φ := 𝟙`) and the outer `(A ⊗ B) ⌣ C` cup (with `A := A ⊗ B`,
`φ := 𝟙`). No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left); foundations:dim-shift -/
theorem tateCup_shiftUp_delta_left (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom
          (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q)) ≫
        tateCup A B C φ (p + 1) q =
      tateCup (shiftUp A) B (shiftUp C) (shiftUpPairingLeft A B C φ) p q ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact C) (p + q) ≫
        eqToHom (by
          change tateCohomology C ((p + q) + 1)
            = tateCohomology C ((p + 1) + q)
          rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_left
    (shiftUpShortComplex_shortExact A) (shiftUpShortComplex_shortExact C) B
    (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
    (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
      shiftUp_ladder_left_f A B C φ)
    (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
      (shiftUp_ladder_left_g A B C φ).symm) p q
  exact hFd

-- Budget: the stated RHS is a long right-bracketed composite over the shiftUp
-- (cokernel-of-`shiftUpHom`) triple-tensor carrier; with `ind` sealed irreducible
-- (technique 12, section attribute above) its statement elaboration whnf no longer
-- descends into `Ind_G`, bringing it from 1.6M under the 800000 ceiling (measured,
-- elab-api-m5-1-4). Statement byte-unchanged.
-- MEASURED (hygiene-heartbeats-27-2): fails at 200000, passes at 400000 (lowered from
-- 800000). The RHS-bracketing `E`-transport type carries the slot-`A` shifted-pairing
-- `whnf` just past the default ceiling; not covered by TRANSPORT-API.md.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS-bracketing `E`-transport helper for the slot-`A` upward step (M2)**
(`cup-12-5-2-1-2-2-1-1-2`). Computes `E ≫ RHS`, where
`E := (tateδ (shiftUpShortComplex_shortExact A) p ⊗ₘ 𝟙 (Ĥ^q B)) ⊗ₘ 𝟙 (Ĥ^r C)`
and `RHS` is the right-hand side of `IsTateCupAssoc A B C (p+1) q r`
(`isTateCupAssoc_iff`), pushing the first-slot connecting map `tateδ` through the
outer cup `A ⌣ (B⊗C)` (the inner `B ⌣ C` has no first-slot `A` factor, so this is
delta_left with no sign).

Route (M2): associator naturality moves `E` across `(α_ …).hom`; the two
`𝟙_{Ĥ^{p+1}A} ⊗ₘ (·)` / `tateδ ⊗ₘ (𝟙_B ⊗ₘ 𝟙_C)` factors merge and split so that
`tateCup_shiftUp_delta_left A (B⊗C) (A⊗(B⊗C)) 𝟙 p (q+r)` folds `tateδ` into the
outer cup, carrying the `map (α_ A B C).inv` / `eqToHom` tail through.  The leading
associator/identity are stated over the `tateδ`-codomain object
`tateCohomology ((shiftUpShortComplex A).X₁) (p+1)` (defeq to
`tateCohomology A (p+1)`) so no defeq is forced at the `E ≫ α.hom` junction.  The
combine child `cup-12-5-2-1-2-2-1-1-3` consumes this up to that defeq.  No added
hypotheses.

blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftUp step (RHS) -/
theorem tateCup_assoc_shiftUp_step_mp_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q)))
        (𝟙 (tateCohomology C r)) ≫
      ((α_ (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1))
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1)))
          (tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) (p + 1) (q + r) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring])) =
      ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
          (tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (shiftUp A) (B ⊗ C) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring])) := by
  -- Move `E` across `(α_ …).hom` via associator naturality (term-mode, so no motive
  -- type-check touches the `.X₁`/`.X₃` defeq junctions).
  have hnat :
      tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
            (𝟙 (tateCohomology B q)))
          (𝟙 (tateCohomology C r)) ≫
        (α_ (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1))
            (tateCohomology B q) (tateCohomology C r)).hom =
      (α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (tensorHom (𝟙 (tateCohomology B q))
            (𝟙 (tateCohomology C r))) :=
    MonoidalCategory.associator_naturality _ _ _
  -- Merge `(tateδ ⊗ (𝟙_B ⊗ 𝟙_C)) ≫ (𝟙 ⊗ cupBC) = tateδ ⊗ cupBC`.
  have hm :
      (TateCohomology.δ (shiftUpShortComplex_shortExact A) p ⊗ₘ
          (𝟙 (tateCohomology B q) ⊗ₘ
            𝟙 (tateCohomology C r))) ≫
        (𝟙 (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1)) ⊗ₘ
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) =
      TateCohomology.δ (shiftUpShortComplex_shortExact A) p ⊗ₘ
        tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]
  -- Split `tateδ ⊗ cupBC = (𝟙 ⊗ cupBC) ≫ (tateδ ⊗ 𝟙_{Ĥ(B⊗C)(q+r)})`.
  have hsplit :
      TateCohomology.δ (shiftUpShortComplex_shortExact A) p ⊗ₘ
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r =
      (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p) ⊗ₘ
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        (TateCohomology.δ (shiftUpShortComplex_shortExact A) p ⊗ₘ
          𝟙 (tateCohomology (B ⊗ C) (q + r))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  -- Fold `tateδ` into the outer cup `A ⌣ (B⊗C)` (delta_left, no sign).
  have hdl := tateCup_shiftUp_delta_left A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r)
  -- Assemble the head `(E ≫ α.hom) ≫ (𝟙 ⊗ cupBC) ≫ outerCup` in term mode.
  have hstep :
      (tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
            (𝟙 (tateCohomology B q)))
          (𝟙 (tateCohomology C r)) ≫
        (α_ (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1))
            (tateCohomology B q) (tateCohomology C r)).hom) ≫
        (𝟙 (tateCohomology ((shiftUpShortComplex A).X₁) (p + 1)) ⊗ₘ
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) (p + 1) (q + r) =
      (α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p) ⊗ₘ
          tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (shiftUp A) (B ⊗ C) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
          eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) := by
    rw [hnat, Category.assoc,
      ← Category.assoc (TateCohomology.δ (shiftUpShortComplex_shortExact A) p ⊗ₘ
        (𝟙 (tateCohomology B q) ⊗ₘ 𝟙 (tateCohomology C r))),
      hm, hsplit, Category.assoc, hdl]
  -- Append the common tail `map (α_ A B C).inv ≫ eqToHom` via `reassoc_of%`.
  rw [reassoc_of% hstep]

end ShiftUpDeltaSealInd

end CFT.Cup
