/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateAssocShiftUpA

/-!
# Associativity of the Tate cup product: the shift-up induction steps

The slot-`A` (first-slot) and slot-`B` (middle-slot) shift-up steps of the dimension-shifting
induction for `IsTateCupAssoc A B C p q r`: the right-hand-side `E`-transport helpers
`isTateCupAssoc_shift_mid_up_rhs` / `isTateCupAssoc_shift_left_up_rhs`, the core
reconciliations `tateCup_assoc_shift_left_up_core` / `tateCup_shift_mid_up_core` (with their
LHS/RHS halves and associator-tail bridges), the middle-slot step `isTateCupAssoc_shift_mid_up`,
and the first-slot step `tateCup_assoc_shiftUp_step` (both directions,
`tateCup_assoc_shiftUp_step_mp` / `_mpr`).

blueprint.tex cup:tate (Prop. 2.13).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (port-cup-l17-1, PORT_STANDARD.md rule 1): the source's file-level
-- `attribute [local instance] Fintype.ofFinite` is replaced by a named `local instance` (the
-- sibling idiom of `CFT/Cup/TateAssocShiftUpA.lean`).
noncomputable local instance fintypeOfFiniteTateAssocShiftUpB : Fintype G := Fintype.ofFinite G

section ShiftMidUpRHSHelper
-- The raw `tateδ`'s domain/codomain are `(shiftUpShortComplex ·).X₃`/`.X₁`, defeq to
-- `shiftUp ·`/`·` but not syntactically equal, which makes `rw`/`simp` stall (junction
-- not type-correct under `instances` transparency).  Marking `shiftUp` and
-- `shiftUpShortComplex` locally reducible makes those junction defeqs cheap and keeps the
-- rewrites type-correct, so the associator-naturality + `tateCup_shiftUp_delta_*`
-- transport computation goes through directly (cf. `ShiftMidUpHelper`).

-- The junction defeq checks are expensive; the extra heartbeat budget covers them.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS-bracketing `E`-transport helper for the middle-slot up step**
(`cup-12-5-3-1-3`). Computes `E ≫ RHS`, where `RHS` is the right-hand side of
`IsTateCupAssoc A B C p (q+1) r` (`isTateCupAssoc_iff`) and
`E = (𝟙 ⊗ tateδ (shiftUpShortComplex_shortExact B) q) ⊗ 𝟙`, in the normal form
used by the parent combine `isTateCupAssoc_shift_mid_up` (`cup-12-5-3-1`). The
reduction uses: associator naturality (moving `E` across `(α_ …).hom`),
`tateCup_shiftUp_delta_left B C (B⊗C) 𝟙 q r` on the inner `B ⌣ C` cup (no sign),
and `tateCup_shiftUp_delta_right A (B⊗C) _ 𝟙 p (q+r)` on the outer
`A ⌣ (B⊗C)` cup (one `(-1)^p`), carrying the associator/`eqToHom` tail through.
No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dimension shift (up) -/
theorem isTateCupAssoc_shift_mid_up_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (tensorHom (𝟙 (tateCohomology A p))
          (TateCohomology.δ (shiftUpShortComplex_shortExact B) q))
        (𝟙 (tateCohomology C r)) ≫
      ((α_ (tateCohomology A p) (tateCohomology B (q + 1))
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) (q + 1) r) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p ((q + 1) + r) ≫
        (tateCohomologyFunctor (p + ((q + 1) + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring])) =
      ((-1 : k) ^ p.natAbs) •
        ((α_ (tateCohomology A p)
              (tateCohomology (shiftUp B) q)
              (tateCohomology C r)).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup (shiftUp B) C (shiftUp (B ⊗ C))
              (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
          tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
          eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring]; rfl) ≫
          (tateCohomologyFunctor (p + ((q + 1) + r))).map (α_ A B C).inv ≫
          eqToHom (by rw [show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring])) := by
  -- The reducible attributes on `shiftUp`/`shiftUpShortComplex` (see the section header)
  -- make the `.X₃`/`.X₁` junction defeqs cheap and keep the goal type-correct, so the
  -- transport computation is a direct `rw` chain.  Steps: associator naturality moves
  -- `E` across `(α_ …).hom`; the inner `𝟙 ⊗ ((tateδ ⊗ 𝟙) ≫ cupBC)` is merged and folded
  -- by `tateCup_shiftUp_delta_left B C (B⊗C) 𝟙 q r` (no sign); the resulting inner cup is
  -- split off (`whiskerLeft_comp`), a degree cast `(q+r)+1 = q+1+r` is threaded through the
  -- outer cup (`hbr`), and `tateCup_shiftUp_delta_right A (B⊗C) _ 𝟙 p (q+r)` transports the
  -- outer `A ⌣ (B⊗C)` cup (one `(-1)^p`); finally the sign is pulled out and the `eqToHom`
  -- bookkeeping reconciled.
  rw (transparency := .implicit) [← Category.assoc, MonoidalCategory.associator_naturality,
    Category.assoc]
  rw (transparency := .implicit) [← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        (TateCohomology.δ (shiftUpShortComplex_shortExact B) q ⊗ₘ
          𝟙 (tateCohomology C r)))
      (𝟙 (tateCohomology A p) ⊗ₘ tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) (q + 1) r),
    tensorHom_comp_tensorHom, Category.id_comp,
    tateCup_shiftUp_delta_left B C (B ⊗ C) (𝟙 (B ⊗ C)) q r]
  rw [id_tensorHom, whiskerLeft_comp, whiskerLeft_comp, ← id_tensorHom, ← id_tensorHom,
    ← id_tensorHom]
  have hbr : ∀ (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology (A ⊗ (B ⊗ C)) (p + n) ⟶ W),
      (𝟙 (tateCohomology A p) ⊗ₘ
          eqToHom (congrArg (tateCohomology (B ⊗ C)) e)) ≫
        tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p n ≫ w =
      tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p m ≫
        eqToHom (congrArg (tateCohomology (A ⊗ (B ⊗ C))) (by rw [e])) ≫ w := by
    intro m n e W w; subst e; simp
  rw [Category.assoc, Category.assoc,
    hbr ((q + r) + 1) (q + 1 + r) (by ring),
    ← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        TateCohomology.δ (shiftUpShortComplex_shortExact (B ⊗ C)) (q + r))
      (tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p ((q + r) + 1)),
    tateCup_shiftUp_delta_right A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r)]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc,
    eqToHom_trans_assoc]
  rfl

end ShiftMidUpRHSHelper

section ShiftLeftUpRHSHelper

-- MEASURED (hygiene-heartbeats-27-2): fails at 200000, passes at 400000 (lowered from
-- 800000). Residual nested `(A⊗B)⊗C` ModuleCat whnf/isDefEq during type elaboration
-- (ELABORATION.md 13); not covered by TRANSPORT-API.md (seam-δ owns the shiftUp
-- junction rewrite, not this nested-tensor reduction).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS-bracketing `E`-transport helper for the first-slot upward step**
(`cup-12-5-2-1-2-2-2-2`). Computes `E ≫ RHS`, where
`E := (tateδ (shiftUpShortComplex_shortExact A) p ⊗ₘ 𝟙 (Ĥ^q B)) ⊗ₘ 𝟙 (Ĥ^r C)`
and `RHS` is the right-hand side of `IsTateCupAssoc A B C (p+1) q r`
(`isTateCupAssoc_iff`), in the normal form used by the parent combine
`tateCup_assoc_shiftUp_step_mpr` (`cup-12-5-2-1-2-2-2`). First-slot mirror of
`isTateCupAssoc_shift_mid_up_rhs`; it is SIMPLER — no `(-1)^p` sign, the inner
`B ⌣ C` cup is fixed, and a single `tateCup_shiftUp_delta_left` pushes the
first-slot `tateδ` through the outer `A ⌣ (B⊗C)` cup.

Reduction: `associator_naturality` commutes `E` across `(α_ …).hom` (the `tateδ`
lands on the first slot of `A ⌣ (B⊗C)`, the B,C factors carrying `𝟙`); the fixed
inner cup slides left of the `tateδ` (`hswap`, tensor interchange);
`tateCup_shiftUp_delta_left A (B⊗C) (A⊗(B⊗C)) 𝟙 p (q+r)` pushes the `tateδ`
through the outer cup (no sign), landing it on the outer `shiftUp (A⊗(B⊗C))`
target with the degree bridge `(p+(q+r))+1 = (p+1)+(q+r)`. The
`(tateCohomologyFunctor _).map (α_ A B C).inv` tail is carried through unchanged.
No added hypotheses. Consumed together with `tateCup_shift_left_up_lhs`
(`cup-12-5-2-1-2-2-2-1`, up to the `shiftUp_assoc_left_square` bridge) to close
`tateCup_assoc_shiftUp_step_mpr`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A dimension shift (up), RHS
theorem isTateCupAssoc_shift_left_up_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q)))
        (𝟙 (tateCohomology C r)) ≫
      ((α_ (tateCohomology A (p + 1)) (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology A (p + 1)))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
        tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) (p + 1) (q + r) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map
            (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring])) =
      ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
        tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r) ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G)) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map
            (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring])) := by
  -- As in `isTateCupAssoc_shift_mid_up_rhs`, the raw `tateδ`'s domain/codomain are
  -- `(shiftUpShortComplex A).X₃`/`.X₁`, defeq to `shiftUp A`/`A` but not syntactically
  -- equal, so `rw`/`simp` (reducible-transparency matching) stall on the associator and
  -- transports.  We therefore perform every junction-crossing rewrite inside standalone
  -- term-mode `have`s whose stated endpoints are well-typed (checked at default
  -- transparency), sidestepping the whole-goal motive type-check.
  -- `hnat`: associator naturality moves `E` across `(α_ …).hom`; the `tateδ` lands on
  -- the first slot of the retensored triple.
  have hnat :
      tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
            (𝟙 (tateCohomology B q)))
          (𝟙 (tateCohomology C r)) ≫
        (α_ (tateCohomology A (p + 1)) (tateCohomology B q)
            (tateCohomology C r)).hom =
      (α_ (tateCohomology ((shiftUpShortComplex A).X₃) p) (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (tensorHom (𝟙 (tateCohomology B q))
            (𝟙 (tateCohomology C r))) :=
    MonoidalCategory.associator_naturality _ _ _
  -- `hswap`: the fixed inner `B ⌣ C` cup slides left of the first-slot `tateδ`
  -- (tensor interchange; both `𝟙`-legs collapse).
  have hswap :
      tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (tensorHom (𝟙 (tateCohomology B q))
            (𝟙 (tateCohomology C r))) ≫
        tensorHom (𝟙 (tateCohomology A (p + 1)))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) =
      tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
        tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology (B ⊗ C : Rep k G) (q + r))) := by
    -- With `shiftUp` locally reducible the `simp only` already closes the goal.
    rw (transparency := .implicit) [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      id_tensorHom_id, Category.id_comp, Category.comp_id]
  -- `hstep = (E ≫ α.hom) ≫ (𝟙 ⊗ cupBC) = α'(shiftUp A) ≫ ((𝟙 ⊗ cupBC) ≫ (tateδ ⊗ 𝟙))`,
  -- assembled purely in term mode so no motive type-check touches the `.X₃`/`.X₁`
  -- junctions; its endpoints are well-typed, so `rw [hstep]` is safe.
  have hstep :
      (tensorHom (tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
            (𝟙 (tateCohomology B q)))
          (𝟙 (tateCohomology C r)) ≫
        (α_ (tateCohomology A (p + 1)) (tateCohomology B q)
            (tateCohomology C r)).hom) ≫
        tensorHom (𝟙 (tateCohomology A (p + 1)))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) =
      (α_ (tateCohomology ((shiftUpShortComplex A).X₃) p) (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        (tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
            (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
          tensorHom (TateCohomology.δ (shiftUpShortComplex_shortExact A) p)
            (𝟙 (tateCohomology (B ⊗ C : Rep k G) (q + r)))) :=
    (congrArg (· ≫ tensorHom (𝟙 (tateCohomology A (p + 1)))
        (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r)) hnat).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q)
            (tateCohomology C r)).hom ≫ ·) hswap))
  -- `hpush`: push the first-slot `tateδ` through the outer `A ⌣ (B⊗C)` cup (no sign),
  -- landing it on the outer `shiftUp (A⊗(B⊗C))` target.
  have hpush := tateCup_shiftUp_delta_left A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
    (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + r)
  -- Bring `d ≫ oc` adjacent.  The junction between `d = tateδ ⊗ 𝟙`
  -- (codomain uses `(shiftUpShortComplex A).X₁`) and the outer cup `oc` (domain uses
  -- `A`) is only defeq, not syntactic, so `rw`/`simp` associativity — which elaborate
  -- their equation arguments at *reducible* transparency — stall on it.  We instead
  -- build the two associativity steps as standalone `have`s (elaborated at *default*
  -- transparency, which reduces `.X₁` to `A`), then rewrite with them; afterwards
  -- REMAINING (cup-12-5-2-1-2-2-2-2-1): `hnat`/`hswap`/`hstep` have folded `E` across
  -- the associator and slid the fixed inner `B ⌣ C` cup left of the first-slot
  -- `tateδ`, so (after `simp only [← Category.assoc]; rw [hstep]`) the LHS is the
  -- left-associated `((((α'.hom ≫ (t1sh ≫ d)) ≫ oc) ≫ map) ≫ eqToHom)` with
  -- `d = tateδ ⊗ 𝟙`, `oc = tateCup A (B⊗C) (A⊗(B⊗C)) 𝟙 (p+1) (q+r)`, and `hpush :
  -- d ≫ oc = shc ≫ tateδ_{A⊗(B⊗C)} ≫ eqToHom` (`tateCup_shiftUp_delta_left`) is the
  -- last rewrite needed.  The obstruction is purely mechanical: folding `hpush`
  -- requires making `d ≫ oc` adjacent, but every `rw`/`simp`/explicit `Category.assoc`
  -- that would reassociate across the `d`–`oc` junction re-checks the *defeq-only*
  -- `(shiftUpShortComplex A).X₁ =?= A` (codomain of `tateδ` vs. domain of the outer
  -- cup) at reducible transparency and stalls (`Application type mismatch`), while the
  -- mirror `.X₃ =?= shiftUp A` junction blocks the `reassoc_of% hpush` route.  Only
  -- `hpush` itself carries the reconciled types.  See the task notes for the four
  -- attempted routes; deferred to a focused child task.
  simp only [← Category.assoc]
  rw [hstep]
  -- With `shiftUp`/`shiftUpShortComplex` locally reducible (section attribute), the
  -- `(shiftUpShortComplex A).X₁ =?= A` / `.X₃ =?= shiftUp A` junctions reduce, so plain
  -- `simp`/`rw` now cross the `d`–`oc` junction: right-associate, fold `hpush`
  -- (`tateCup_shiftUp_delta_left`) turning `d ≫ oc` into `shc ≫ tateδ ≫ eqToHom`, then
  -- collapse the adjacent `eqToHom`s.
  simp only [Category.assoc]
  rw [reassoc_of% hpush]

end ShiftLeftUpRHSHelper

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Associator-tail bridge for the first-slot upward combine core RHS**
(`cup-12-5-2-1-2-2-2-3-2-1`, helper). First-slot mirror of
`tateCup_shift_mid_up_core_rhs_bridge` (`cup-12-5-3-1-4-2-1-1`). The pure
`tateδ`-naturality + `eqToHom` degree reconciliation that remains after
`tateCup_assoc_shift_left_up_core_rhs`'s outer `(tateCup_isTateCup).functorial`
cup bridge has folded the `shiftUp`-pairing outer cup of `M_R` into the canonical
`𝟙`-pairing outer cup of `R₀` followed by `map fC`
(`fC = shiftUpPairingLeft A (B⊗C) (A⊗(B⊗C)) 𝟙`). It equates `R₀`'s associator
tail `map (α_ (shiftUp A) B C).inv ≫ Θ` against `M_R`'s
`map fC ≫ tateδ (shiftUpSES (A⊗(B⊗C))) ≫ eqToHom ≫ map (α_ A B C).inv ≫ eqToHom`.

Proof route (mirror of `tateCup_shift_mid_up_core_rhs_bridge`): from
`shiftUp_assoc_left_square A B C` derive `fC ≫ shiftUpMap (α_ A B C).inv =
(α_ (shiftUp A) B C).inv ≫ fC'` (`fC' = shiftUpPairingLeft A B (A⊗B) 𝟙 ▷ C ≫
shiftUpPairingLeft (A⊗B) C ((A⊗B)⊗C) 𝟙`), commute `tateδ` naturality via
`Foundations.tateδ_shiftUpShortComplex_naturality (α_ A B C).inv`, and reconcile
the `p+(q+r)`/`(p+q)+r` degree casts with `tateδ_eqToHom` and `eqToHom_trans`.
Term-mode `Eq.trans`/`congrArg`-style slides keep the `tateδ` `.X₁`/`.X₃`
junction `eqToHom` motive type-correct. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A shift (up), RHS associator tail
theorem tateCup_assoc_shift_left_up_core_rhs_bridge (p q r : ℤ) (A B C : Rep k G) :
    (tateCohomologyFunctor (p + (q + r))).map
          (α_ (CFT.Foundations.shiftUp A) B C).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring]) ≫
        (tateCohomologyFunctor (p + q + r)).map
          (MonoidalCategory.whiskerRight
              (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
            shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
        eqToHom (by rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring])
      = (tateCohomologyFunctor (p + (q + r))).map
            (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = (p + 1) + q + r by ring]; rfl) := by
  -- Generic degree-cast slide (subst-based): slide an `eqToHom` degree cast past a
  -- functor `map` in trailing-`w` form.
  have mapS : ∀ {X Y : Rep k G} (f : X ⟶ Y) (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology Y n ⟶ W),
      eqToHom (congrArg (tateCohomology X) e) ≫
          (tateCohomologyFunctor n).map f ≫ w
        = (tateCohomologyFunctor m).map f ≫
          eqToHom (congrArg (tateCohomology Y) e) ≫ w := by
    intro X Y f m n e W w; subst e; simp
  -- Junction-safe slide of a degree cast past `map fC'` (source `(shiftUp A ⊗ B) ⊗ C`,
  -- target `shiftUp ((A⊗B)⊗C) = (shiftUpShortComplex ((A⊗B)⊗C)).X₃`; closed by `rfl`).
  have hcastfC' : ∀ (m : ℤ) (h : p + (q + r) = m) {W : ModuleCat k}
      (w : tateCohomology
            (CFT.Foundations.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₃ m ⟶ W),
      eqToHom (congrArg (tateCohomology
            (((CFT.Foundations.shiftUp A) ⊗ B) ⊗ C : Rep k G)) h) ≫
          (tateCohomologyFunctor m).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫ w
        = (tateCohomologyFunctor (p + (q + r))).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
          eqToHom (congrArg (tateCohomology
              (CFT.Foundations.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₃) h) ≫ w := by
    intro m h W w; subst h; rfl
  -- `tateδ` naturality across `(α_ A B C).inv` (τ₁ = `(α_ A B C).inv`,
  -- τ₃ = `shiftUpMap (α_ A B C).inv`), at base degree `p + (q + r)`.
  have hnat := CFT.Foundations.tateδ_shiftUpShortComplex_naturality (α_ A B C).inv (p + (q + r))
  simp only [shiftUpShortComplexHom_τ₁, shiftUpShortComplexHom_τ₃] at hnat
  -- Rep-level associator square (from `shiftUp_assoc_left_square`): folds `fC ≫
  -- shiftUpMap (α_ A B C).inv` into `(α_ (shiftUp A) B C).inv ≫ fC'`.
  have hsqRep :
      (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        shiftUpMap (α_ A B C).inv
      = (α_ (CFT.Foundations.shiftUp A) B C).inv ≫
          (MonoidalCategory.whiskerRight
              (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
            shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
    rw [show shiftUpMap (α_ A B C).inv = (shiftUpMapIso (α_ A B C)).inv from rfl,
      Iso.comp_inv_eq]
    simp only [Category.assoc]
    rw [← shiftUp_assoc_left_square A B C, Iso.inv_hom_id_assoc]
  -- Lift `hsqRep` through `(tateCohomologyFunctor (p+(q+r))).map`.
  have hsqMap :
      (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpMap (α_ A B C).inv)
      = (tateCohomologyFunctor (p + (q + r))).map
            (α_ (CFT.Foundations.shiftUp A) B C).inv ≫
          (tateCohomologyFunctor (p + (q + r))).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
    simp only [← Functor.map_comp]
    rw [hsqRep]
  -- RHS: slide `eqToHom` past `map (α_ A B C).inv`, commute `tateδ` naturality
  -- (`hnat`), fold the two `map`s via `hsqMap`.  LHS: slide `eqToHom` past `map fC'`
  -- and `tateδ`, then reconcile the trailing degree casts.
  rw [mapS (α_ A B C).inv ((p + (q + r)) + 1) ((p + 1) + (q + r)) (by ring),
    reassoc_of% hnat,
    reassoc_of% hsqMap,
    hcastfC' ((p + q) + r) (by ring),
    reassoc_of% (tateδ_eqToHom (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C))
      (show (p + (q + r) : ℤ) = (p + q) + r by ring))]
  simp only [eqToHom_trans]

-- Stated (as the mid-slot mirror `tateCup_shift_mid_up_core_rhs`) with NO local
-- reducibility on `shiftUp`/`shiftUpShortComplex`: `M_R` is written with `shiftUp A`
-- (defeq to the RHS-helper's `(shiftUpShortComplex A).X₃`, so the assembly's `.trans`
-- still typechecks) rather than the `.X₃` projection, so no reducibility is needed
-- to elaborate the statement and `whnf` never unfolds the huge cokernel objects.
-- The first-slot statement is nonetheless heavier to elaborate than the mid-slot
-- template `tateCup_shift_mid_up_core_rhs` (the `shiftUpPairingLeft` cup codomain
-- `shiftUp (A ⊗ (B ⊗ C))` forces a marginally deeper `whnf` at the `tateδ` junction),
-- so the heartbeat budget is raised from 1600000 to 6000000 (as used by other
-- statements in this file); 1600000 deterministically times out at `whnf`.
-- ELABORATION.md technique 4 (opaque-def core, never `abbrev`): the inline RHS-bridge
-- statement below drives a deep nested-tensor `whnf`/`isDefEq` at STATEMENT position
-- (matching the two sides' `shiftUp (A ⊗ (B ⊗ C))` codomains) that timed out at 800000
-- and forced a 6000000 override.  Sealing each side of the equation as an opaque
-- `noncomputable def` lets the theorem's type elaborate over the def heads (no
-- nested-tensor reduction); the def bodies are unfolded at the top of the proof and
-- each def elaborates independently under budget.  `cup-12-5-2-1-2-2-2-3-2` /
-- ELABORATION child `elab-api-m5-3-1`.
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- LHS composite `R₀ ≫ Θ` of `tateCup_assoc_shift_left_up_core_rhs`, sealed as an
opaque `noncomputable def` (ELABORATION.md technique 4).  Written byte-identically to
the original inline LHS so the consumer's `rw` matches after unfolding.  The two
`eqToHom (by rw [show …])` degree casts are self-pinning, so no return-type ascription
is needed. -/
noncomputable def tateCup_assoc_shift_left_up_core_rhs_lhs (p q r : ℤ) (A B C : Rep k G) :=
    (((α_ (tateCohomology (CFT.Foundations.shiftUp A) p)
              (tateCohomology B q)
              (tateCohomology C r)).hom ≫
          tensorHom (𝟙 (tateCohomology (CFT.Foundations.shiftUp A) p))
            (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
          tateCup (CFT.Foundations.shiftUp A) (B ⊗ C : Rep k G)
              ((CFT.Foundations.shiftUp A ⊗ (B ⊗ C)) : Rep k G)
              (𝟙 ((CFT.Foundations.shiftUp A ⊗ (B ⊗ C)) : Rep k G)) p (q + r) ≫
          (tateCohomologyFunctor (p + (q + r))).map
              (α_ (CFT.Foundations.shiftUp A) B C).inv ≫
          eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])) ≫
        ((tateCohomologyFunctor (p + q + r)).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
                (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) (p + q + r) ≫
            eqToHom (by rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring])))

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- RHS composite `M_R` of `tateCup_assoc_shift_left_up_core_rhs`, sealed opaque
(ELABORATION.md technique 4).  Faithful to the original inline `M_R`; the two trailing
degree casts are written in the self-pinning `eqToHom (by rw [show …]; rfl)` form and
the `.map (α_ A B C).inv` ascription is dropped (mirroring the mid-slot template
`tateCup_shift_mid_up_core_rhs` and the bridge lemma `…_rhs_bridge`), so the def body
elaborates without a return-type ascription (`by congr 1; ring` would leave the cast
target an unpinned metavariable inside an unascribed def). -/
noncomputable def tateCup_assoc_shift_left_up_core_rhs_rhs (p q r : ℤ) (A B C : Rep k G) :=
    ((α_ (tateCohomology (CFT.Foundations.shiftUp A) p)
            (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology (CFT.Foundations.shiftUp A) p))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
        tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r) ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G)) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = (p + 1) + q + r by ring]))

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS functorial bridge for the first-slot upward combine core**
(`cup-12-5-2-1-2-2-2-3-2`). First-slot mirror of `tateCup_shift_mid_up_core_rhs`
(`cup-12-5-3-1-4-2`). Rewrites the fully `shiftUp`-transported right bracketing
`M_R` (= the RHS of `isTateCupAssoc_shift_left_up_rhs`, `cup-12-5-2-1-2-2-2-2`,
which carries the associator tail `map (α_ A B C).inv`) as the canonical
`𝟙`-pairing right bracketing `R₀` of `IsTateCupAssoc (shiftUp A) B C p q r`
(the RHS of `isTateCupAssoc_iff` for the triple `(shiftUp A, B, C)` at bidegree
`(p, q, r)`) postcomposed by the SAME common outer-target transport `Θ` exposed
by the LHS bridge `tateCup_assoc_shift_left_up_core_lhs` (`cup-12-5-2-1-2-2-2-3-1`),
so the combine (`cup-12-5-2-1-2-2-2-3-3`) can cancel it.

The two shiftUp-*pairing* cups of `M_R` bridge to canonical `𝟙`-pairing cups via
`(tateCup_isTateCup).functorial`; the residual associator `map (α_ A B C).inv` on
`shiftUp (A ⊗ (B ⊗ C))` is reconciled with the base `map (α_ (shiftUp A) B C).inv`
of `R₀` by applying `(tateCohomologyFunctor _).map` to the Rep-level ladder square
`shiftUp_assoc_left_square A B C`, bridged past the outer `tateδ` with
`Foundations.tateδ_naturality` on `shiftUpShortComplexHom (α_ A B C).inv`, so that
the outer target `shiftUp ((A ⊗ B) ⊗ C)` is exposed and both bridges end in the
identical `Θ` (ending in `tateδ (shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C))
(p + q + r) ≫ eqToHom`). No added hypotheses.

Stated in the orientation `R₀ ≫ Θ = M_R` (mirroring the mid-slot template
`tateCup_shift_mid_up_core_rhs`, whose comment notes this orientation is what
elaborates cleanly: `M_R`'s `shiftUp`-pairing cups sit in Rep-forcing positions,
so the equation type is determined by `M_R` while `R₀ ≫ Θ` is pinned by the
`: Rep k G` ascriptions — the reversed `M_R = R₀ ≫ Θ` form triggers a `whnf`
timeout at statement elaboration). The combine `cup-12-5-2-1-2-2-2-3-3` takes
`.symm`. Proof deferred to `cup-12-5-2-1-2-2-2-3-2-1`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A shift (up), RHS bridge
theorem tateCup_assoc_shift_left_up_core_rhs (p q r : ℤ) (A B C : Rep k G) :
    tateCup_assoc_shift_left_up_core_rhs_lhs p q r A B C
      = tateCup_assoc_shift_left_up_core_rhs_rhs p q r A B C := by
  unfold tateCup_assoc_shift_left_up_core_rhs_lhs tateCup_assoc_shift_left_up_core_rhs_rhs
  have hcup := tateCup_isTateCup (k := k) (G := G)
  -- Outer cup functorial bridge (bidegree (p, q+r)): the `shiftUpPairingLeft A (B⊗C)`
  -- outer cup of `M_R` equals the canonical `𝟙`-pairing outer cup of `R₀` postcomposed
  -- by `map fC` (`fC = shiftUpPairingLeft A (B⊗C) (A⊗(B⊗C)) 𝟙`).  The inner cup
  -- `tateCup B C (B⊗C) 𝟙` is already canonical (identical on both sides), so unlike
  -- the mid slot no inner functorial bridge is needed.
  have hOuter := hcup.functorial (𝟙 (CFT.Foundations.shiftUp A))
    (𝟙 (B ⊗ C : Rep k G))
    (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (𝟙 ((CFT.Foundations.shiftUp A ⊗ (B ⊗ C)) : Rep k G))
    (shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) p (q + r)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hOuter
  -- Fold `M_R`'s outer cup to `R₀`'s canonical cup ≫ `map fC`, then discharge the pure
  -- `tateδ`-naturality + `eqToHom` degree reconciliation of the two associator tails
  -- with `tateCup_assoc_shift_left_up_core_rhs_bridge`.
  simp only [Category.assoc]
  rw [reassoc_of% hOuter, tateCup_assoc_shift_left_up_core_rhs_bridge p q r A B C]
  -- After folding `M_R`'s outer cup (`hOuter`) and the associator-tail bridge, both
  -- sides are the identical canonical assembly; the residual `eqToHom` proof terms differ
  -- only by proof irrelevance, so `rfl` (default transparency) closes what `rw`'s
  -- syntactic terminal check leaves open.

section ShiftLeftUpCoreLHS

-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 (`isDefEq` timeout), passes at
-- 600000 (lowered from 800000). Residual nested `(A⊗B)⊗C` ModuleCat whnf/isDefEq
-- (ELABORATION.md 13); not covered by TRANSPORT-API.md (seam-δ owns the shiftUp
-- junction, not this nested-tensor reduction).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **LHS bridge for the first-slot upward combine core** (`cup-12-5-2-1-2-2-2-3-1`).
Rewrites `M_L`, the fully `shiftUp`-transported left bracketing (EXACTLY the
right-hand side of `tateCup_shift_left_up_lhs`, `cup-12-5-2-1-2-2-2-1`: the two
`shiftUpPairingLeft` cups building to `shiftUp ((A⊗B)⊗C)` then
`tateδ … ≫ eqToHom`), as the canonical `𝟙`-pairing LEFT bracketing `L₀` of
`IsTateCupAssoc (shiftUp A) B C p q r` (the LHS of `isTateCupAssoc_iff` for the
triple `(shiftUp A, B, C)` at `(p,q,r)`) postcomposed by the common outer-target
transport `Θ = (tateCohomologyFunctor (p+q+r)).map ((shiftUpPairingLeft A B (A⊗B) 𝟙 ▷ C) ≫`
`shiftUpPairingLeft (A⊗B) C ((A⊗B)⊗C) 𝟙) ≫ tateδ (shiftUpSES ((A⊗B)⊗C)) (p+q+r) ≫ eqToHom`.
This `Θ` is pinned identically to the one used by the RHS bridge
`cup-12-5-2-1-2-2-2-3-2`.

First-slot mirror of `tateCup_shift_mid_up_core_lhs` (`cup-12-5-3-1-4-1`). The
leading `eqToHom` of `M_L` is the `rfl`-cast `(shiftUpShortComplex A).X₃ = shiftUp A`
(the identity, absorbed by `Category.id_comp` once `shiftUpShortComplex` is locally
reducible); the remaining `S_L = L₀ ≫ Θ` is exactly the master bracket equality
`tateCup_shift_left_up_lhs_master` (`cup-12-5-2-1-2-2-1-1-3-1`), which folds each
`shiftUpPairingLeft` cup to its canonical `𝟙`-pairing cup via
`(tateCup_isTateCup).functorial`. The outer `tateδ` stays fixed on
`shiftUp ((A⊗B)⊗C)`, so no `tateδ` naturality is needed here. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A dim shift (up), LHS bridge
theorem tateCup_assoc_shift_left_up_core_lhs (p q r : ℤ) (A B C : Rep k G) :
    eqToHom (congrArg
        (fun M : Rep k G =>
          MonoidalCategory.tensorObj
            (MonoidalCategory.tensorObj
              (tateCohomology M p) (tateCohomology B q))
            (tateCohomology C r))
        (rfl : (CFT.Foundations.shiftUpShortComplex A).X₃ = CFT.Foundations.shiftUp A)) ≫
      (MonoidalCategory.tensorHom
          (tateCup (CFT.Foundations.shiftUp A) B (CFT.Foundations.shiftUp (A ⊗ B))
            (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
          (𝟙 (tateCohomology C r)) ≫
        tateCup (CFT.Foundations.shiftUp (A ⊗ B)) C (CFT.Foundations.shiftUp ((A ⊗ B) ⊗ C))
            (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
            eqToHom (by
              rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]))
      = eqToHom (congrArg
          (fun M : Rep k G =>
            MonoidalCategory.tensorObj
              (MonoidalCategory.tensorObj
                (tateCohomology M p) (tateCohomology B q))
              (tateCohomology C r))
          (rfl : (CFT.Foundations.shiftUpShortComplex A).X₃ = CFT.Foundations.shiftUp A)) ≫
        ((MonoidalCategory.tensorHom
            (tateCup (CFT.Foundations.shiftUp A) B ((CFT.Foundations.shiftUp A ⊗ B : Rep k G))
              (𝟙 ((CFT.Foundations.shiftUp A ⊗ B : Rep k G))) p q)
            (𝟙 (tateCohomology C r)) ≫
          tateCup ((CFT.Foundations.shiftUp A ⊗ B : Rep k G)) C
            (((CFT.Foundations.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G))
            (𝟙 (((CFT.Foundations.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G))) (p + q) r) ≫
        ((tateCohomologyFunctor (p + q + r)).map
            ((shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) ▷ C) ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
            eqToHom (by rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]))) := by
  -- Both sides carry the identical leading `eqToHom` bridge `X₃ = shiftUp A` (the
  -- `rfl`-cast identity); keeping it on the RHS as well makes the equation type
  -- share the syntactic domain `F X₃`, avoiding the full-`cokernel` `whnf` blowup
  -- that unifying `F X₃ =?= F (shiftUp A)` would otherwise force in the equation
  -- type. After the bridge, the residual `S_L = L₀ ≫ Θ` is exactly the master
  -- bracket equality `tateCup_shift_left_up_lhs_master`, so a single `rw` closes it.
  rw [tateCup_shift_left_up_lhs_master p q r A B C]

end ShiftLeftUpCoreLHS

section ShiftLeftUpCore

-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 (`isDefEq` timeout), passes at
-- 600000 (lowered from 800000). Consumer core assembling the nested `(A⊗B)⊗C` bridges;
-- residual nested-tensor whnf/isDefEq during the `rw` alignment (ELABORATION.md 13);
-- not covered by TRANSPORT-API.md (seam-δ owns the junction, not this reduction).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **First-slot upward combine core** (`cup-12-5-2-1-2-2-2-3-3`). Assembles the
first-slot (`A`) upward associativity core `M_L = M_R` from the induction
hypothesis `h : IsTateCupAssoc (shiftUp A) B C p q r` together with the two
functorial bridges `tateCup_assoc_shift_left_up_core_lhs` (`cup-12-5-2-1-2-2-2-3-1`)
and `tateCup_assoc_shift_left_up_core_rhs` (`cup-12-5-2-1-2-2-2-3-2`).

`M_L` is EXACTLY the RHS of `tateCup_shift_left_up_lhs` (`cup-12-5-2-1-2-2-2-1`)
and `M_R` is EXACTLY the RHS of `isTateCupAssoc_shift_left_up_rhs`
(`cup-12-5-2-1-2-2-2-2`), copied verbatim so the assembly
`cup-12-5-2-1-2-2-2-4` (`lhs_helper.trans (core.trans rhs_helper.symm)`) lines up.

Proof (mirror of the intended `tateCup_shift_mid_up_core` combine, `cup-12-5-3-1-4-3`):
`rw [isTateCupAssoc_iff] at h` turns `h` into the canonical `𝟙`-pairing equality
`L₀ = R₀` for the triple `(shiftUp A, B, C)` at `(p, q, r)`. The LHS bridge rewrites
`M_L` as `eqToHom ≫ (L₀ ≫ Θ)`, the RHS bridge rewrites `R₀ ≫ Θ` as `M_R`, and
`congrArg (· ≫ Θ) h` bridges `L₀ ≫ Θ` to `R₀ ≫ Θ`. The `.X₃`/`shiftUp A` defeq
junctions are discharged by `exact` at default transparency. Faithful, no added
hypotheses beyond `h`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A dim shift (up), combine core
theorem tateCup_assoc_shift_left_up_core (A B C : Rep k G) (p q r : ℤ)
    (h : IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftUp A) B C p q r) :
    eqToHom (congrArg
        (fun M : Rep k G =>
          MonoidalCategory.tensorObj
            (MonoidalCategory.tensorObj
              (tateCohomology M p) (tateCohomology B q))
            (tateCohomology C r))
        (rfl : (CFT.Foundations.shiftUpShortComplex A).X₃ = CFT.Foundations.shiftUp A)) ≫
      (MonoidalCategory.tensorHom
          (tateCup (CFT.Foundations.shiftUp A) B (CFT.Foundations.shiftUp (A ⊗ B))
            (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
          (𝟙 (tateCohomology C r)) ≫
        tateCup (CFT.Foundations.shiftUp (A ⊗ B)) C (CFT.Foundations.shiftUp ((A ⊗ B) ⊗ C))
            (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
            eqToHom (by
              rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]))
      = ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
            (tateCohomology B q)
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
          (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
        tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r) ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G)) (p + (q + r)) ≫
        eqToHom (by congr 1; ring) ≫
        (tateCohomologyFunctor ((p + 1) + (q + r))).map
            (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
        eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring]; rfl)) := by
  -- Rewrite chain instead of a term-mode `.trans` combine, so no default-
  -- transparency `whnf` is ever forced (the previous timeout at 16M heartbeats).
  -- With `shiftUp`/`shiftUpShortComplex` locally reducible, the `.X₃ ↦ shiftUp A`
  -- and `eqToHom (congrArg _ rfl) ↦ 𝟙` junctions collapse at reducible
  -- transparency, so each `rw` matches syntactically and the residual eqToHom
  -- bridge is absorbed by `simp only [eqToHom_refl, Category.id_comp]`.
  --   coreLHS  = e ≫ (L₀ ≫ Θ)   [LHS bridge]
  --            = e ≫ (R₀ ≫ Θ)   [rw h : L₀ = R₀]
  --            = e ≫ M_R         [RHS bridge]
  --            = coreRHS          [eqToHom_refl bridge collapse]
  rw [isTateCupAssoc_iff] at h
  -- `tateCup_assoc_shift_left_up_core_rhs` is now stated over the opaque def heads
  -- (ELABORATION.md technique 4); unfold them in a local copy so its LHS matches the
  -- expanded `R₀ ≫ Θ` that the LHS bridge + `h` leave in the goal, exactly as before.
  have hrhs := tateCup_assoc_shift_left_up_core_rhs p q r A B C
  unfold tateCup_assoc_shift_left_up_core_rhs_lhs tateCup_assoc_shift_left_up_core_rhs_rhs at hrhs
  rw [tateCup_assoc_shift_left_up_core_lhs p q r A B C, h, hrhs]
  rfl

end ShiftLeftUpCore

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **LHS functorial bridge for the middle-slot upward combine core**
(`cup-12-5-3-1-4-1`). Rewrites the fully `shiftUp`-transported left bracketing
`S_L` of `tateCup_shift_mid_up_core` as the canonical `𝟙`-pairing left bracketing
`L₀` of `ih A (shiftUp B) C` (base bidegree `(p, q, r)`, see `isTateCupAssoc_iff`)
postcomposed by the common outer-target transport `Θ`.

Both shiftUp-*pairing* cups of `S_L` bridge to their canonical `𝟙`-pairing cups
via `(tateCup_isTateCup).functorial` with the trivial squares
`(𝟙 ⊗ 𝟙) ≫ φ' = 𝟙 ≫ φ'` (inner, `fC = shiftUpPairingRight A B (A⊗B) 𝟙`) and
`(fA ⊗ 𝟙) ≫ φ' = 𝟙 ≫ (fA ▷ C ≫ φ')` (outer, `fA = shiftUpPairingRight A B (A⊗B) 𝟙`),
so that the residual functor-`map` factors collect into
`Θ = (tateCohomologyFunctor (p+q+r)).map ((shiftUpPairingRight A B (A⊗B) 𝟙 ▷ C) ≫`
`shiftUpPairingLeft (A⊗B) C ((A⊗B)⊗C) 𝟙) ≫ tateδ (shiftUpSES ((A⊗B)⊗C)) (p+q+r) ≫ eqToHom`.
The outer `tateδ` stays fixed on `shiftUp ((A⊗B)⊗C)`, so no `tateδ` naturality is
needed here. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (up), LHS bridge
theorem tateCup_shift_mid_up_core_lhs (p q r : ℤ) (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (tateCup A (CFT.Foundations.shiftUp B) (CFT.Foundations.shiftUp (A ⊗ B))
          (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
        (𝟙 (tateCohomology C r)) ≫
      tateCup (CFT.Foundations.shiftUp (A ⊗ B)) C (CFT.Foundations.shiftUp ((A ⊗ B) ⊗ C))
          (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
          eqToHom (by
            rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring]))
      = (MonoidalCategory.tensorHom
            (tateCup A (CFT.Foundations.shiftUp B) (A ⊗ CFT.Foundations.shiftUp B)
              (𝟙 (A ⊗ CFT.Foundations.shiftUp B)) p q)
            (𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ CFT.Foundations.shiftUp B) C ((A ⊗ CFT.Foundations.shiftUp B) ⊗ C)
              (𝟙 ((A ⊗ CFT.Foundations.shiftUp B) ⊗ C)) (p + q) r) ≫
        ((tateCohomologyFunctor (p + q + r)).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
            eqToHom (by
              rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring])) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  -- Inner cup functorial bridge: `shiftUpPairingRight` cup = `𝟙`-cup ≫ map(pairing).
  have hfun1 := hcup.functorial (𝟙 A) (𝟙 (CFT.Foundations.shiftUp B))
    (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B)))
    (𝟙 (A ⊗ CFT.Foundations.shiftUp B))
    (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B)))
    (by rw [MonoidalCategory.id_tensorHom_id]) p q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun1
  -- Outer cup functorial bridge along `fA = shiftUpPairingRight A B (A⊗B) 𝟙`.
  have hfun2 := hcup.functorial (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B)))
    (𝟙 C)
    (MonoidalCategory.whiskerRight (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) C ≫
      shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
    (𝟙 ((A ⊗ CFT.Foundations.shiftUp B) ⊗ C))
    (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
    (by rw [MonoidalCategory.tensorHom_id, Category.id_comp]) (p + q) r
  rw [CategoryTheory.Functor.map_id] at hfun2
  rw [hfun1, MonoidalCategory.comp_tensor_id, Category.assoc, reassoc_of% hfun2]
  simp only [Category.assoc]

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Associator-tail bridge for the middle-slot upward combine core RHS**
(`cup-12-5-3-1-4-2-1-1`). The pure `tateδ`-naturality + `eqToHom` degree
reconciliation that remains after `tateCup_shift_mid_up_core_rhs`'s two
`(tateCup_isTateCup).functorial` cup bridges have folded both `shiftUp`-pairing
cups of `S_R` into the canonical `𝟙`-pairing cups of `R₀` followed by
`map fC` (`fC = (A ◁ shiftUpPairingLeft B C (B⊗C) 𝟙) ≫ shiftUpPairingRight A (B⊗C)
(A⊗(B⊗C)) 𝟙`).  It equates the two associator tails:
`R₀`'s `map (α_ A (shiftUp B) C).inv ≫ Θ` (with `Θ` the outer-target transport on
`(A⊗B)⊗C`) against `S_R`'s `map fC ≫ tateδ (shiftUpSES (A⊗(B⊗C))) ≫ eqToHom ≫
map (α_ A B C).inv ≫ eqToHom`.

Proof route (see task `cup-12-5-3-1-4-2-1-1`): from `shiftUp_assoc_mid_square A B C`
derive `fC ≫ shiftUpMap (α_ A B C).inv = (α_ A (shiftUp B) C).inv ≫ fC'`
(`fC' = shiftUpPairingRight A B (A⊗B) 𝟙 ▷ C ≫ shiftUpPairingLeft (A⊗B) C ((A⊗B)⊗C)
𝟙`), use `Foundations.tateδ_shiftUpShortComplex_naturality (α_ A B C).inv` to commute
`tateδ (shiftUpSES (A⊗(B⊗C))) ≫ map (α_ A B C).inv` into `map (shiftUpMap (α_ A B C).inv)
≫ tateδ (shiftUpSES ((A⊗B)⊗C))`, and reconcile the `p+(q+r)`/`(p+q)+r` degree
expressions with `tateδ_eqToHom` and `eqToHom_trans` (mirrors the slot-`A` sibling
`tateCup_assoc_shiftUp_step_mp_rhs_master_tailL`).  Needs the term-mode
`Eq.trans`/`congrArg` assembly (not a global `rw`) to keep the `tateδ` `.X₁`/`.X₃`
junction `eqToHom` motive type-correct.  No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (up), RHS associator tail
theorem tateCup_shift_mid_up_core_rhs_bridge (p q r : ℤ) (A B C : Rep k G) :
    (tateCohomologyFunctor (p + (q + r))).map
          (α_ A (CFT.Foundations.shiftUp B) C).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring]) ≫
        (tateCohomologyFunctor (p + q + r)).map
          (MonoidalCategory.whiskerRight
              (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) C ≫
            shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
        eqToHom (by rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring])
      = (tateCohomologyFunctor (p + (q + r))).map
            ((A ◁ shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C))) ≫
              shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring]; rfl) ≫
        (tateCohomologyFunctor (p + ((q + 1) + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring]; rfl) := by
  -- Generic degree-cast slides (subst-based; cf. `mapS`/`delS` of
  -- `isTateCupAssoc_shift_right_up_lhs`, TateAssocShiftRight.lean ~280): slide an
  -- `eqToHom` degree cast past a functor `map` and past a `tateδ`, both in the
  -- trailing-`w` form so they fire on the right-associated goal.
  have mapS : ∀ {X Y : Rep k G} (f : X ⟶ Y) (m n : ℤ) (e : m = n) {W : ModuleCat k}
      (w : tateCohomology Y n ⟶ W),
      eqToHom (congrArg (tateCohomology X) e) ≫
          (tateCohomologyFunctor n).map f ≫ w
        = (tateCohomologyFunctor m).map f ≫
          eqToHom (congrArg (tateCohomology Y) e) ≫ w := by
    intro X Y f m n e W w; subst e; simp
  -- Junction-safe slide of a degree cast past `map fC'` (cast phrased over the
  -- `tateδ` `.X₃` junction, closed by `rfl` — `id_comp`/`comp_id` are definitional in
  -- `ModuleCat`; cf. `hcast3` of `tateCup_assoc_shiftUp_step_mp_rhs_master_tailR`).
  have hcastfC' : ∀ (m : ℤ) (h : p + (q + r) = m) {W : ModuleCat k}
      (w : tateCohomology
            (CFT.Foundations.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₃ m ⟶ W),
      eqToHom (congrArg (tateCohomology
            ((A ⊗ CFT.Foundations.shiftUp B) ⊗ C : Rep k G)) h) ≫
          (tateCohomologyFunctor m).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫ w
        = (tateCohomologyFunctor (p + (q + r))).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
          eqToHom (congrArg (tateCohomology
              (CFT.Foundations.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₃) h) ≫ w := by
    intro m h W w; subst h; rfl
  -- `tateδ` naturality across `(α_ A B C).inv` (τ₁ = `(α_ A B C).inv`,
  -- τ₃ = `shiftUpMap (α_ A B C).inv`), at base degree `p + (q + r)`.
  have hnat := CFT.Foundations.tateδ_shiftUpShortComplex_naturality (α_ A B C).inv (p + (q + r))
  simp only [shiftUpShortComplexHom_τ₁, shiftUpShortComplexHom_τ₃] at hnat
  -- Rep-level associator square (from `shiftUp_assoc_mid_square`): folds `fC ≫
  -- shiftUpMap (α_ A B C).inv` into `(α_ A (shiftUp B) C).inv ≫ fC'`.
  have hsqRep :
      ((A ◁ shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        shiftUpMap (α_ A B C).inv
      = (α_ A (CFT.Foundations.shiftUp B) C).inv ≫
          (MonoidalCategory.whiskerRight
              (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
            shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
    rw [show shiftUpMap (α_ A B C).inv = (shiftUpMapIso (α_ A B C)).inv from rfl,
      Iso.comp_inv_eq]
    simp only [Category.assoc]
    rw [← shiftUp_assoc_mid_square A B C, Iso.inv_hom_id_assoc]
  -- Lift `hsqRep` through `(tateCohomologyFunctor (p+(q+r))).map`.
  have hsqMap :
      (tateCohomologyFunctor (p + (q + r))).map
          ((A ◁ shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
            shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpMap (α_ A B C).inv)
      = (tateCohomologyFunctor (p + (q + r))).map
            (α_ A (CFT.Foundations.shiftUp B) C).inv ≫
          (tateCohomologyFunctor (p + (q + r))).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
    simp only [← Functor.map_comp]
    rw [hsqRep]
  -- RHS: slide `eqToHom` past `map (α_ A B C).inv`, commute `tateδ` naturality
  -- (`hnat`), fold the two `map`s via `hsqMap`.  LHS: slide `eqToHom` past `map fC'`
  -- and `tateδ`, then reconcile the trailing degree casts.
  rw [mapS (α_ A B C).inv ((p + (q + r)) + 1) (p + ((q + 1) + r)) (by ring),
    reassoc_of% hnat,
    reassoc_of% hsqMap,
    hcastfC' ((p + q) + r) (by ring),
    reassoc_of% (tateδ_eqToHom (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C))
      (show (p + (q + r) : ℤ) = (p + q) + r by ring))]
  -- Both tails are already right-associated (all rewrites used trailing-`w`/reassoc
  -- forms), so the two adjacent `eqToHom`s merge WITHOUT `Category.assoc`; the two
  -- merged casts have proof-irrelevant defeq endpoints (`.X₁ ≡ (A⊗B)⊗C`); with
  -- `shiftUpShortComplex` `implicit_reducible` upstream, `simp only` closes the goal.
  simp only [eqToHom_trans]

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **RHS functorial bridge for the middle-slot upward combine core**
(`cup-12-5-3-1-4-2`). Rewrites the fully `shiftUp`-transported right bracketing
`S_R` of `tateCup_shift_mid_up_core` (which carries the associator tail) as the
canonical `𝟙`-pairing right bracketing `R₀` of `ih A (shiftUp B) C` (base bidegree
`(p, q, r)`, see `isTateCupAssoc_iff`) postcomposed by the SAME common
outer-target transport `Θ` exposed by the LHS bridge `tateCup_shift_mid_up_core_lhs`
(`cup-12-5-3-1-4-1`), so the combine (`cup-12-5-3-1-4-3`) can cancel it.

The two shiftUp-*pairing* cups of `S_R` bridge to canonical `𝟙`-pairing cups via
`(tateCup_isTateCup).functorial`; the residual associator `map (α_ A B C).inv` on
`shiftUp (A ⊗ (B ⊗ C))` is reconciled with the base `map (α_ A (shiftUp B) C).inv`
of `R₀` by applying `(tateCohomologyFunctor _).map` to the Rep-level ladder square
`shiftUp_assoc_mid_square A B C`, bridged past the outer `tateδ` with
`Foundations.tateδ_shiftUpShortComplex_naturality` on `(α_ A B C).hom`. No added
hypotheses.

Stated in the orientation `R₀ ≫ Θ = S_R` (the combine `cup-12-5-3-1-4-3` takes
`.symm`); this orientation is what elaborates cleanly (`S_R`'s cups are all in
Rep-forcing positions so the equation type is determined by `S_R` while the
`shiftUp B` universe in `R₀` is pinned by the `: Rep k G` ascriptions). Proof
deferred to `cup-12-5-3-1-4-2-1`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (up), RHS bridge
theorem tateCup_shift_mid_up_core_rhs (p q r : ℤ) (A B C : Rep k G) :
    (((α_ (tateCohomology A p)
              (tateCohomology (CFT.Foundations.shiftUp B : Rep k G) q)
              (tateCohomology C r)).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup (CFT.Foundations.shiftUp B : Rep k G) C
              ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C : Rep k G)
              (𝟙 ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C : Rep k G)) q r) ≫
          tateCup A ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C : Rep k G)
            (A ⊗ ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C : Rep k G) : Rep k G)
            (𝟙 (A ⊗ ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C : Rep k G) : Rep k G)) p (q + r) ≫
          (tateCohomologyFunctor (p + (q + r))).map
            (α_ A (CFT.Foundations.shiftUp B : Rep k G) C).inv ≫
          eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])) ≫
        ((tateCohomologyFunctor (p + q + r)).map
            (MonoidalCategory.whiskerRight
                (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) C ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) ≫
          TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
            eqToHom (by
              rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring])))
      = ((α_ (tateCohomology A p)
            (tateCohomology (CFT.Foundations.shiftUp B : Rep k G) q)
            (tateCohomology C r)).hom ≫
        tensorHom (𝟙 (tateCohomology A p))
          (tateCup (CFT.Foundations.shiftUp B) C (CFT.Foundations.shiftUp (B ⊗ C))
            (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
        tateCup A (CFT.Foundations.shiftUp (B ⊗ C)) (CFT.Foundations.shiftUp (A ⊗ (B ⊗ C)))
          (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
        TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring]; rfl) ≫
        (tateCohomologyFunctor (p + ((q + 1) + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring]; rfl)) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  -- Inner cup functorial bridge (bidegree (q,r)): the `shiftUpPairingLeft B C` cup
  -- equals the canonical `𝟙`-pairing cup postcomposed by `map (shiftUpPairingLeft B C …)`.
  have hInner := hcup.functorial (𝟙 (CFT.Foundations.shiftUp B)) (𝟙 C)
    (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C)))
    (𝟙 ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C))
    (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C)))
    (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) q r
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hInner
  -- Outer cup functorial bridge (bidegree (p, q+r)) along `fB = shiftUpPairingLeft B C`,
  -- `fC = (A ◁ shiftUpPairingLeft B C) ≫ shiftUpPairingRight A (B⊗C)`.
  have hOuter := hcup.functorial (𝟙 A)
    (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C)))
    ((A ◁ shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C))) ≫
      shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))))
    (𝟙 (A ⊗ ((CFT.Foundations.shiftUp B : Rep k G) ⊗ C)))
    (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))))
    (by rw [MonoidalCategory.id_tensorHom, Category.id_comp]) p (q + r)
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at hOuter
  -- The two functorial cup bridges reduce `S_R` (RHS) to `R₀`'s canonical cups
  -- followed by `map fC` (`fC = (A ◁ shiftUpPairingLeft B C) ≫ shiftUpPairingRight A (B⊗C)`);
  -- what remains is the pure `tateδ`-naturality + `eqToHom` degree reconciliation of the
  -- two associator tails, discharged by `tateCup_shift_mid_up_core_rhs_bridge`.
  rw [hInner]
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hOuter, tateCup_shift_mid_up_core_rhs_bridge p q r A B C]

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Middle-slot upward combine core** (`cup-12-5-3-1-4`). The final
`shiftUp`-transported associativity equation for the middle slot: the two
fully-transported bracketings `S_L` (shift on the outer `(A⊗B)⊗C` target) and
`S_R` (shift on the outer `A⊗(B⊗C)` target, carrying the associator tail) agree.
This is the mathematical heart of `isTateCupAssoc_shift_mid_up` after the
`E`-transport helpers `tateCup_shift_mid_up_lhs` (`cup-12-5-3-1-2`) and
`isTateCupAssoc_shift_mid_up_rhs` (`cup-12-5-3-1-3`) have peeled off the common
`(-1)^p` and reduced each side to its `shiftUp B` bracketing. It follows from
`ih A (shiftUp B) C` (associativity in the base bidegree `(p, q, r)` for the
shifted middle module) reconciled with `shiftUp_assoc_mid_square A B C` and
`(tateCup_isTateCup).functorial` bridging the `shiftUp`-pairing cups to the
canonical `𝟙`-pairing cups of `ih`, together with `tateδ` naturality. No added
hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (up), core combine
theorem tateCup_shift_mid_up_core (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (tateCup A (CFT.Foundations.shiftUp B) (CFT.Foundations.shiftUp (A ⊗ B))
          (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
        (𝟙 (tateCohomology C r)) ≫
      tateCup (CFT.Foundations.shiftUp (A ⊗ B)) C (CFT.Foundations.shiftUp ((A ⊗ B) ⊗ C))
          (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
          eqToHom (by
            rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring]))
      = ((α_ (tateCohomology A p)
              (tateCohomology (shiftUp B) q)
              (tateCohomology C r)).hom ≫
          tensorHom (𝟙 (tateCohomology A p))
            (tateCup (shiftUp B) C (shiftUp (B ⊗ C))
              (shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C))) q r) ≫
          tateCup A (shiftUp (B ⊗ C)) (shiftUp (A ⊗ (B ⊗ C)))
            (shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C)))) p (q + r) ≫
          TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C))) (p + (q + r)) ≫
          eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring]; rfl) ≫
          (tateCohomologyFunctor (p + ((q + 1) + r))).map (α_ A B C).inv ≫
          eqToHom (by rw [show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring]; rfl)) := by
  -- Decomposed (see task cup-12-5-3-1-4 notes): the two shiftUp-transported
  -- bracketings each bridge to the canonical `𝟙`-pairing cups of `ih A (shiftUp B) C`
  -- via `(tateCup_isTateCup).functorial` + `Foundations.tateδ_naturality`, reconciled
  -- through `shiftUp_assoc_mid_square A B C`; the residual equation is exactly
  -- `ih A (shiftUp B) C` (base bidegree `(p,q,r)`), unfolded by `isTateCupAssoc_iff`.
  -- Split into the LHS bridge (cup-12-5-3-1-4-1), the RHS bridge
  -- (cup-12-5-3-1-4-2), and the ih-combine (cup-12-5-3-1-4-3).
  -- `ih A (shiftUp B) C` at base bidegree `(p, q, r)`, unfolded to `L₀ = R₀`.
  have hih := (isTateCupAssoc_iff A (CFT.Foundations.shiftUp B) C p q r).mp
    (ih A (CFT.Foundations.shiftUp B) C)
  -- `S_L = L₀ ≫ Θ` (LHS bridge); `L₀ = R₀` (`hih`); `R₀ ≫ Θ = S_R` (RHS bridge).
  -- Term-mode `Eq.trans` with `hih.symm ▸` (rather than `rw`) so the `.X₁`/`.obj`
  -- defeq junctions do not stall `rw`'s syntactic motive check (parent RUN 9 note).
  exact (tateCup_shift_mid_up_core_lhs p q r A B C).trans
    (hih.symm ▸ tateCup_shift_mid_up_core_rhs p q r A B C)

/-- **Middle-slot (`B`) dimension-shift step, upward** (`cup:tate` associativity,
slot `B`). If the associativity identity holds for *all* modules in bidegree
`(p, q, r)`, then it holds for all modules in bidegree `(p, q + 1, r)`.

Proof (blueprint `cup:tate`, dimension shifting on slot `B`): for a module `B`,
use the shift-up short exact sequence `0 → B → Ind_G(B) → shiftUp B → 0`
(`Foundations.shiftUpShortComplex`), whose middle term `Ind_G(B)` is Tate-acyclic
(`Foundations.isZero_tateCohomology_ind_full`), so the connecting map
`tateδ` is an isomorphism `Ĥ^q(shiftUp B) ≅ Ĥ^{q+1}(B)`
(`isIso_tateδ_of_acyclic_middle`). The `B` slot occurs as the second factor of
the outer cup `(A ⊗ B) ⌣ C` on the left bracketing and as the first factor of the
inner cup `B ⌣ C` on the right bracketing, so `IsTateCup.delta_right` (outer) and
`IsTateCup.delta_left` (inner) transport the `(p, q, r)` identity for `shiftUp B`
to the `(p, q + 1, r)` identity for `B`, the two `(-1)^p` signs reconciling with
the associator naturality via the `φ`-compatible shifted pairings from
`cup-12-3-2`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dimension shift (up)
theorem isTateCupAssoc_shift_mid_up (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) : IsTateCupAssoc (k := k) (G := G) A B C p (q + 1) r := by
  -- The middle-slot connecting map `tateδ (shiftUpSES B) q` is an iso (`Ind_G B`
  -- Tate-acyclic), so `E = (𝟙_{ĤᵖA} ⊗ tateδ) ⊗ 𝟙_{ĤʳC}` is an iso; use the LITERAL
  -- `shiftUpShortComplex_shortExact B` (not a local `have`) so `E` matches the
  -- transport helpers `tateCup_shift_mid_up_lhs` / `isTateCupAssoc_shift_mid_up_rhs`
  -- verbatim (see task notes RUN 6 gotcha).
  have hδB : IsIso (TateCohomology.δ
      (CFT.Foundations.shiftUpShortComplex_shortExact B) q) :=
    isIso_tateδ_of_acyclic_middle (CFT.Foundations.shiftUpShortComplex_shortExact B)
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full B n) q
  have : IsIso (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
      (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact B) q)) := by
    rw [MonoidalCategory.id_tensorHom]; infer_instance
  have : IsIso (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact B) q))
      (𝟙 (tateCohomology C r))) := by
    rw [MonoidalCategory.tensorHom_id]; infer_instance
  -- Reduce to `E ≫ LHS = E ≫ RHS` on the `shiftUp B` triple tensor.
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact B) q))
      (𝟙 (tateCohomology C r)))).1 ?_
  -- `E ≫ LHS = (-1)^p • S_L` and `E ≫ RHS = (-1)^p • S_R` by the two transport
  -- helpers; the residual `S_L = S_R` is the combine core `tateCup_shift_mid_up_core`.
  -- Term-mode `Eq.trans` chain (instead of `rw`) so the `.X₁ = B` / `.obj = tateCohomology`
  -- defeq junctions are discharged by `exact` at default transparency rather than by
  -- `rw`'s syntactic motive check (which stalls on the semireducible junction post-merge).
  exact (tateCup_shift_mid_up_lhs p q r A B C).trans
    ((congrArg (fun x => ((-1 : k) ^ p.natAbs) • x)
        (tateCup_shift_mid_up_core p q r ih A B C)).trans
      (isTateCupAssoc_shift_mid_up_rhs A B C p q r).symm)


/-- **Fully abstract combine for the slot-A upward associativity step**
(`cup-12-5-2-1-2-2-1-1-3-3`). All morphisms are opaque, so the chain composition
and the `Θ`-cancellation are performed over abstract arrows — no `whnf` on the
concrete `tateδ`/`map` composites occurs inside this lemma. Only the final
instantiation in `tateCup_assoc_shiftUp_step_mp` crosses concrete defeq. Given
M1 (`E ≫ LA = SL`), the LEFT master (`SL = Lp ≫ Θ`), the `(p+1,q,r)` hypothesis
(`LA = RA`), M2 (`E ≫ RA = SR`) and the RIGHT master (`SR = Rp ≫ Θ`) with a
common iso `Θ`, cancel `Θ` and re-add `inv E` to land
`inv E ≫ Lp = inv E ≫ Rp`. -/
private theorem tateCup_assoc_shiftUp_combine {𝒞 : Type*} [Category 𝒞]
    {W X V Z : 𝒞} (E : W ⟶ X) [IsIso E]
    {LA RA : X ⟶ V} {SL SR : W ⟶ V} {Lp Rp : W ⟶ Z} {Θ : Z ⟶ V} [IsIso Θ]
    (m1 : E ≫ LA = SL) (mL : SL = Lp ≫ Θ)
    (hh : LA = RA) (m2 : E ≫ RA = SR) (mR : SR = Rp ≫ Θ) :
    inv E ≫ Lp = inv E ≫ Rp := by
  have hstep : Lp ≫ Θ = Rp ≫ Θ := by
    rw [← mL, ← mR, ← m1, ← m2, hh]
  have hLR : Lp = Rp := by
    have h' := congrArg (fun t => t ≫ inv Θ) hstep
    simpa using h'
  rw [hLR]

section ShiftLeftUpStep
-- The master/M1/M2 helper statements mention `tateδ` whose domain/codomain are the
-- `(shiftUpShortComplex ·).X₃`/`.X₁` objects, defeq to `shiftUp ·`/`·` but not
-- syntactically equal; crossing those junctions during the final assembly forces an
-- expensive (post-reorg divergent) `whnf` under `instances` transparency.  Marking
-- `shiftUp`/`shiftUpShortComplex` locally reducible makes those junction defeqs cheap
-- (cf. the sibling helper sections above), which is what lets the term-mode combine
-- go through under the raised heartbeat budget.

/- **First-slot dimension-shift step (shiftUp), for associativity** (blueprint
`cup:tate` associativity clause, dimension-shifting propagation in slot `A`). The
associativity identity in bidegree `(p + 1, q, r)` for `A` is equivalent to the
one in bidegree `(p, q, r)` for `shiftUp A`, transported along the first-slot Tate
connecting isomorphism of the whole-group shift SES
`0 → A → Ind_G(A) → shiftUp A → 0` (middle term `Ind_G(A)` Tate-acyclic by
`CFT.Foundations.isZero_tateCohomology_ind_full`, so `tateδ` is an isomorphism by
`isIso_tateδ_of_acyclic_middle`), using `IsTateCup.delta_left`
(`tateCup_isTateCup`), the pairings `indPairingLeft`/`shiftUpPairingLeft`, and the
ladder squares `shiftUp_ladder_left_f`/`_g`. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftUp step (mp)
/-- **Forward implication** of `tateCup_assoc_shiftUp_step`: the associativity
identity in bidegree `(p + 1, q, r)` for `A` implies the one in bidegree
`(p, q, r)` for `shiftUp A`. Precompose by the first-slot connecting iso
`(tateδ (shiftUpSES A) p ⊗ 𝟙) ▷ 𝟙` (iso via `isIso_tateδ_of_acyclic_middle`,
`Ind_G A` Tate-acyclic) and push the `δ` factor rightward through the cups whose
first slot involves `A` using `tateCup_shiftUp_delta_left`, reconciling the two
bracketings via `shiftUp_assoc_left_square` and `Foundations.tateδ_naturality`.
Faithful half of the biconditional; no added hypotheses. -/
theorem tateCup_assoc_shiftUp_step_mp (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k:=k) (G:=G) A B C (p + 1) q r →
      IsTateCupAssoc (k:=k) (G:=G) (CFT.Foundations.shiftUp A) B C p q r := by
  intro _h
  -- The first-slot Tate connecting map of the whole-group shift SES
  -- `0 → A → Ind_G A → shiftUp A → 0` at degree `p` is the isomorphism
  -- `Ĥ^p(shiftUp A) ≅ Ĥ^{p+1}(A)` (middle term `Ind_G A` Tate-acyclic).
  have hSA := CFT.Foundations.shiftUpShortComplex_shortExact A
  have hδA : IsIso (TateCohomology.δ hSA p) :=
    isIso_tateδ_of_acyclic_middle hSA
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full A n) p
  -- `E_inner = tateδ hSA p ⊗ 𝟙_{Ĥ^q B}` and `E = E_inner ⊗ 𝟙_{Ĥ^r C}` are isos
  -- `(Ĥ^p(shiftUp A) ⊗ Ĥ^q B) ⊗ Ĥ^r C → (Ĥ^{p+1}A ⊗ Ĥ^q B) ⊗ Ĥ^r C`; the goal
  -- `shiftUp A` domain equals the codomain of `inv E`, and `inv E`'s domain is the
  -- `(p+1, A)` hypothesis domain, so cancelling `inv E` as an epi reduces to the
  -- `(p+1, q, r)` equation.
  have hEin : IsIso (MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
      (𝟙 (tateCohomology B q))) := by
    rw [show MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
          (𝟙 (tateCohomology B q))
        = (MonoidalCategory.tensorIso (asIso (TateCohomology.δ hSA p))
            (Iso.refl (tateCohomology B q))).hom from by
      rw [MonoidalCategory.tensorIso_hom, asIso_hom, Iso.refl_hom]]
    infer_instance
  have hE : IsIso (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))) := by
    rw [MonoidalCategory.tensorHom_id]; infer_instance
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (inv (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))))).1 ?_
  -- REMAINING (`cup-12-5-2-1-2-2-1-1-3-3`): assemble `S_L = S_R` from M1
  -- (`E ≫ LHS_A^{p+1} = S_L`, `tateCup_shift_left_up_lhs`), `_h`
  -- (`LHS_A^{p+1} = RHS_A^{p+1}`) and M2 (`E ≫ RHS_A^{p+1} = S_R`,
  -- `tateCup_assoc_shiftUp_step_mp_rhs`); rewrite both ends by the LEFT/RIGHT master
  -- bracket equalities (`tateCup_shift_left_up_lhs_master`,
  -- `tateCup_assoc_shiftUp_step_mp_rhs_master`) into `LHS'(shiftUp A) ≫ Θ`,
  -- `RHS'(shiftUp A) ≫ Θ` with the SAME target iso `Θ`, then right-cancel `Θ`
  -- (`cancel_iso_postcomp`) and re-add `inv E`.  All four helpers are now visible
  -- here (this theorem was moved out of `TateAssocZero.lean` so it imports
  -- `TateAssocShiftUpA`).  To avoid the divergent `whnf` in the concrete `.trans`
  -- chain, the combine + Θ-cancellation is done in the fully abstract helper
  -- `tateCup_assoc_shiftUp_combine`; only the instantiation below touches concrete
  -- terms.
  have hEq := (isTateCupAssoc_iff (k := k) (G := G) A B C (p + 1) q r).1 _h
  have hM1 := tateCup_shift_left_up_lhs p q r A B C
  rw [eqToHom_refl, Category.id_comp] at hM1
  have hLm := tateCup_shift_left_up_lhs_master p q r A B C
  have hM2 := tateCup_assoc_shiftUp_step_mp_rhs A B C p q r
  have hRm := tateCup_assoc_shiftUp_step_mp_rhs_master A B C p q r
  -- `Θ = map (shiftUpPairingLeft ▷ C ≫ shiftUpPairingLeft) ≫ tateδ ≫ eqToHom` is an iso:
  -- both pairings are isos (`isIso_shiftUpPairingLeft_id`), `tateδ` is iso for the
  -- acyclic-middle whole-group shift SES, and `eqToHom` is iso.
  have := isIso_shiftUpPairingLeft_id A B
  have := isIso_shiftUpPairingLeft_id (A ⊗ B : Rep k G) C
  have : IsIso (TateCohomology.δ
      (CFT.Foundations.shiftUpShortComplex_shortExact (((A ⊗ B) ⊗ C : Rep k G))) (p + q + r)) :=
    isIso_tateδ_of_acyclic_middle
      (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G))
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full ((A ⊗ B) ⊗ C : Rep k G) n)
      (p + q + r)
  have : IsIso
      ((tateCohomologyFunctor (p + q + r)).map
          ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
            shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
              (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
        TateCohomology.δ
            (CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) (p + q + r) ≫
          eqToHom (by rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring])) := by
    infer_instance
  exact tateCup_assoc_shiftUp_combine _ hM1 hLm hEq hM2 hRm

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftUp step (mpr)
/-- **Backward implication** of `tateCup_assoc_shiftUp_step`: the associativity
identity in bidegree `(p, q, r)` for `shiftUp A` implies the one in bidegree
`(p + 1, q, r)` for `A`. Same first-slot `tateCup_shiftUp_delta_left` machinery as
the forward half, cancelling the connecting isomorphism on the other side.
Faithful half of the biconditional; no added hypotheses. -/
theorem tateCup_assoc_shiftUp_step_mpr (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k:=k) (G:=G) (CFT.Foundations.shiftUp A) B C p q r →
      IsTateCupAssoc (k:=k) (G:=G) A B C (p + 1) q r := by
  intro _h
  -- The first-slot Tate connecting map of the whole-group shift SES
  -- `0 → A → Ind_G A → shiftUp A → 0` at degree `p` is the isomorphism
  -- `Ĥ^p(shiftUp A) ≅ Ĥ^{p+1}(A)` (middle term `Ind_G A` Tate-acyclic).
  -- We use the LITERAL `shiftUpShortComplex_shortExact A` for the connecting map
  -- (not a local `have hSA := …`) so that `E` matches the transport helpers
  -- `tateCup_shift_left_up_lhs` / `isTateCupAssoc_shift_left_up_rhs` verbatim —
  -- cf. the `isTateCupAssoc_shift_mid_up` note.
  have hδA : IsIso (TateCohomology.δ
      (CFT.Foundations.shiftUpShortComplex_shortExact A) p) :=
    isIso_tateδ_of_acyclic_middle (CFT.Foundations.shiftUpShortComplex_shortExact A)
      (fun n => CFT.Foundations.isZero_tateCohomology_ind_full A n) p
  -- `E_inner = tateδ p ⊗ 𝟙_{Ĥ^q B}` and `E = E_inner ⊗ 𝟙_{Ĥ^r C}` are isos.
  have hEin : IsIso (MonoidalCategory.tensorHom
      (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p)
      (𝟙 (tateCohomology B q))) := by
    rw [show MonoidalCategory.tensorHom
          (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q))
        = (MonoidalCategory.tensorIso
            (asIso (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p))
            (Iso.refl (tateCohomology B q))).hom from by
      rw [MonoidalCategory.tensorIso_hom, asIso_hom, Iso.refl_hom]]
    infer_instance
  have hE : IsIso (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p)
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))) := by
    rw [MonoidalCategory.tensorHom_id]; infer_instance
  -- The first-slot connecting iso `E : (Ĥ^p(shiftUp A) ⊗ Ĥ^q B) ⊗ Ĥ^r C
  -- ≅ (Ĥ^{p+1}A ⊗ Ĥ^q B) ⊗ Ĥ^r C` is the domain map of the `(p+1,q,r)` equation,
  -- so cancelling it as an epi reduces the goal to `E ≫ LHS = E ≫ RHS`, an equation
  -- on the shifted triple tensor to be reconciled with `_h`.
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p)
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r)))).1 ?_
  -- `E ≫ LHS = E ≫ RHS`: transport `E` through each bracketing via the two E-transport
  -- helpers and combine with the associativity core.  `tateCup_shift_left_up_lhs`
  -- rewrites `E ≫ LHS` as `M_L` (`= eqToHom ≫ (…)`), `tateCup_assoc_shift_left_up_core`
  -- (fed `_h`) equates `M_L = M_R`, and `isTateCupAssoc_shift_left_up_rhs` rewrites
  -- `E ≫ RHS = M_R`; the `.trans` chain closes the goal.  Mirrors the sign-free
  -- `isTateCupAssoc_shift_mid_up` assembly.
  exact (tateCup_shift_left_up_lhs p q r A B C).trans
    ((tateCup_assoc_shift_left_up_core A B C p q r _h).trans
      (isTateCupAssoc_shift_left_up_rhs A B C p q r).symm)

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftUp step
theorem tateCup_assoc_shiftUp_step (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k:=k) (G:=G) A B C (p + 1) q r ↔
      IsTateCupAssoc (k:=k) (G:=G) (CFT.Foundations.shiftUp A) B C p q r :=
  ⟨tateCup_assoc_shiftUp_step_mp A B C p q r,
    tateCup_assoc_shiftUp_step_mpr A B C p q r⟩

end ShiftLeftUpStep

end CFT.Cup
