/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# Associativity of the Tate cup product: slot-`A`/slot-`B` shift-up steps

The shift-up halves of the dimension-shifting induction for `IsTateCupAssoc A B C p q r`:
the seam-phrased LEFT/RIGHT tail reductions of the master move
`tateCup_assoc_shiftUp_step_mp_rhs_master` (over the `δ`-seam `tateShiftUpδ`), the master
move itself, the shift-down first-slot transport `tateCup_shiftDown_delta_left`, the
middle-slot shift-up left-hand side `tateCup_shift_mid_up_lhs`, and the first-slot shift-up
left-hand sides `tateCup_shift_left_up_lhs` / `tateCup_shift_left_up_lhs_master` (assembled
from the `foldInner`/`foldOuter` folds).

blueprint.tex cup:tate (Prop. 2.13).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (port-cup-l16-1, PORT_STANDARD.md rule 1): the source's file-level
-- `attribute [local instance] Fintype.ofFinite` is replaced by a named `local instance` (the
-- sibling idiom of `CFT/Cup/TateAssocSlotA.lean`), `local` so it does not leak downstream.
noncomputable local instance fintypeOfFiniteTateAssocShiftUpA : Fintype G := Fintype.ofFinite G

-- PORT (port-cup-l16-1, PORT_STANDARD.md rule 1 / TechDebt.md §20): the source's section-wide
-- `attribute [local reducible] shiftUp shiftUpShortComplex` toggles (sections `MpRhsMasterTails`,
-- `ShiftMidUpHelper`, `ShiftLeftUpHelper`) and every `set_option maxHeartbeats` were removed: with
-- `shiftUp`/`shiftUpShortComplex` `implicit_reducible` upstream the module compiles at the
-- default budget without them. The heartbeat measurements quoted in the comments below are the
-- source's (`port-source`), kept as history. The four statement-embedded degree casts that
-- relied on the toggle to close `(shiftUpShortComplex X).X₁ = X` after their `rw` now end in
-- `; rfl` (the sibling idiom of `CFT/Cup/TateAssocShiftRight.lean`).

section MpRhsMasterTailsSeam
-- Seam-phrased LEFT/RIGHT tail reductions for
-- `tateCup_assoc_shiftUp_step_mp_rhs_master`.  Phrased over the shift-up `δ`-seam
-- `groupCohomology.tateShiftUpδ` (TransportApi.lean (A″)), which OWNS the cup→`tateδ`
-- `.X₃`/`.X₁` junction once, so these statements elaborate WITHOUT the
-- `attribute [local reducible] shiftUp shiftUpShortComplex` toggle the raw
-- (`tateδ (shiftUpShortComplex_shortExact ·)`-phrased) tails needed — the toggle
-- forced a reducible-junction `whnf` during statement elaboration (measured
-- 879k hb per tail, elab-api-m5-2-1).  The master theorem below re-phrases its
-- raw `tateδ` occurrences to the seam with `tateShiftUpδ_eq` before applying
-- these tails (`elab-api-m5-2-1-1` SESSION 2).

-- Leading-cup `functorial` fold used by the LEFT tail, extracted to its own
-- declaration (ELABORATION.md 4): with `shiftUp` opaque the `functorial`
-- bookkeeping `whnf`s the `shiftUp (A ⊗ (B ⊗ C))` cokernel-tensor object, which is
-- the dominant cost of the tail; isolating it here keeps each declaration's
-- cumulative heartbeats under 800000.
-- MEASURED (hygiene-heartbeats-27-2): fails at 200000, passes at 400000. The
-- `shiftUp`/`shiftUpShortComplex.X₃` cup→`tateδ` junction in the tail-fold type drives a
-- `whnf` just past the default ceiling; not covered by TRANSPORT-API.md (the seam-δ API
-- owns the junction rewrite, not the residual type-elaboration `whnf`).
open TateCohomology CategoryTheory.MonoidalCategory in
private theorem tateCup_assoc_shiftUp_step_mp_rhs_master_tailL_fold
    (A B C : Rep k G) (p q r : ℤ) :
    tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
        (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r)
      = tateCup (shiftUp A) (B ⊗ C : Rep k G) ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)
            (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)) p (q + r) ≫
          (tateCohomologyFunctor (p + (q + r))).map
            (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
  have hfun := (tateCup_isTateCup (k := k) (G := G)).functorial
    (𝟙 (shiftUp A)) (𝟙 (B ⊗ C : Rep k G))
    (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G))
    (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (by simp) p (q + r)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    id_tensorHom_id, Category.id_comp] at hfun
  exact hfun

-- Leading pairing/associator `map`-fold used by the RIGHT tail, extracted to its
-- own declaration (ELABORATION.md 4) for the same reason as the LEFT-tail fold.
open TateCohomology CategoryTheory.MonoidalCategory in
private theorem tateCup_assoc_shiftUp_step_mp_rhs_master_tailR_mapfold
    (A B C : Rep k G) (p q r : ℤ) :
      (tateCohomologyFunctor (p + (q + r))).map (α_ (shiftUp A) B C).inv ≫
        (tateCohomologyFunctor (p + (q + r))).map
          ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
            shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
              (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      = (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫ shiftUpMap (α_ A B C).inv) := by
  have hsq2 :
      (α_ (shiftUp A) B C).inv ≫
          ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
            shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
              (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
        = shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫ shiftUpMap (α_ A B C).inv := by
    have h := shiftUp_assoc_left_square A B C
    -- `shiftUpMap e.inv = (shiftUpMapIso e).inv` through the cokernel-projection API
    -- (`cokernelπ_shiftUpMap`), not by unfolding `shiftUpMap` (the source's `rfl`).
    have hinv : shiftUpMap (α_ A B C).inv = (shiftUpMapIso (α_ A B C)).inv :=
      (cancel_epi (cokernel.π (shiftUpHom (A ⊗ (B ⊗ C) : Rep k G)))).1 (by
        rw [cokernelπ_shiftUpMap]; simp [shiftUpMapIso])
    rw [Iso.inv_comp_eq, ← Category.assoc, h]
    simp only [Category.assoc, hinv, Iso.hom_inv_id, Category.comp_id]
  rw [← CategoryTheory.Functor.map_comp, hsq2]

-- Seam-phrased over `tateShiftUpδ` (no reducible cup→`tateδ` junction `whnf`): measured
-- 769073 hb (`#count_heartbeats`), down from 879379 in the raw `.X₃`-phrased form.  The
-- residual is the intrinsic `shiftUp`-object cup `whnf` of the several statement occurrences
-- (ELABORATION.md 13, genuine cost — no seam left to extract); 800000 covers it.
-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 AND 600000 (`whnf` timeout),
-- passes at 800000. The LEFT-tail reduction crosses the heavy
-- `shiftUp`/`shiftUpShortComplex.X₃` cup→`tateδ` defeq junction inside the `rw` ladder;
-- TRANSPORT-API.md's seam-δ lemmas own the junction rewrite but not this residual
-- multi-factor `whnf` over the shifted short-complex terms.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- LEFT tail (`S_R`-branch) reduction for `tateCup_assoc_shiftUp_step_mp_rhs_master`:
the `Cup_sh ≫ tateδ ≫ … ≫ map (α_ A B C).inv ≫ …` tail equals the common normal form
`Cup_can ≫ map (fC ≫ shiftUpMap (α_ A B C).inv) ≫ tateδ ≫ eqToHom`. -/
-- blueprint.tex cup:tate (Prop. 2.13): assoc, slot-A shiftUp combine (RIGHT master), LEFT tail
private theorem tateCup_assoc_shiftUp_step_mp_rhs_master_tailL (A B C : Rep k G) (p q r : ℤ) :
    tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
        (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r) ≫
      tateShiftUpδ (A ⊗ (B ⊗ C) : Rep k G) (p + (q + r)) ≫
      eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]) ≫
      (tateCohomologyFunctor ((p + 1) + (q + r))).map
        (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
      eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring])
    = tateCup (shiftUp A) (B ⊗ C : Rep k G) ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)
          (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫ shiftUpMap (α_ A B C).inv) ≫
        tateShiftUpδ ((A ⊗ B) ⊗ C : Rep k G) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + q + r by ring]) := by
  have hfold := tateCup_assoc_shiftUp_step_mp_rhs_master_tailL_fold A B C p q r
  have hnat := (tateShiftUpδ_naturality (A := (A ⊗ (B ⊗ C) : Rep k G))
    (B := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv (p + (q + r))).symm
  have hcast1 : ∀ (m : ℤ) (h : (p + (q + r)) + 1 = m) {W : ModuleCat k}
      (w : tateCohomology ((A ⊗ B) ⊗ C : Rep k G) m ⟶ W),
      eqToHom (congrArg (tateCohomology (A ⊗ (B ⊗ C) : Rep k G)) h) ≫
          (tateCohomologyFunctor m).map
            (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫ w
        = (tateCohomologyFunctor ((p + (q + r)) + 1)).map
              (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
            eqToHom (congrArg (tateCohomology ((A ⊗ B) ⊗ C : Rep k G)) h) ≫ w := by
    intro m h W w; subst h; simp
  have hmapfoldL :
      (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
        (tateCohomologyFunctor (p + (q + r))).map (shiftUpMap (α_ A B C).inv)
      = (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫ shiftUpMap (α_ A B C).inv) := by
    rw [← CategoryTheory.Functor.map_comp]
  rw [hfold]
  simp only [Category.assoc]
  rw [hcast1 ((p + 1) + (q + r)) (by ring), reassoc_of% hnat, reassoc_of% hmapfoldL]
  simp only [eqToHom_trans]

-- Seam-phrased over `tateShiftUpδ` (dual to the LEFT tail): measured 769349 hb
-- (`#count_heartbeats`), down from 879729 raw; residual is the intrinsic `shiftUp`-object
-- cup `whnf` (ELABORATION.md 13, genuine cost).  800000 covers it.
-- MEASURED (hygiene-heartbeats-27-2): fails at 400000 AND 600000 (`isDefEq` timeout),
-- passes at 800000. The RIGHT-tail reduction crosses the `map pairΘ ≫ tateδ` shifted
-- pairing junction; the residual `isDefEq` over the `(shiftUp A) ⊗ B ⊗ C` associator route
-- is not covered by TRANSPORT-API.md (seam-δ owns the rewrite, not this defeq).
open TateCohomology CategoryTheory.MonoidalCategory in
/-- RIGHT tail (`RHS'(shiftUp A) ≫ Θ`-branch) reduction for
`tateCup_assoc_shiftUp_step_mp_rhs_master`: the
`Cup_can ≫ map (α_ (shiftUp A) B C).inv ≫ … ≫ map pairΘ ≫ tateδ ≫ …` tail equals the
same common normal form as the LEFT tail. -/
-- blueprint.tex cup:tate (Prop. 2.13): assoc, slot-A shiftUp combine (RIGHT master), RIGHT tail
private theorem tateCup_assoc_shiftUp_step_mp_rhs_master_tailR (A B C : Rep k G) (p q r : ℤ) :
    tateCup (shiftUp A) (B ⊗ C : Rep k G) ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)
        (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)) p (q + r) ≫
      (tateCohomologyFunctor (p + (q + r))).map (α_ (shiftUp A) B C).inv ≫
      eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring]) ≫
      (tateCohomologyFunctor ((p + q) + r)).map
        ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
          shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
      tateShiftUpδ ((A ⊗ B) ⊗ C : Rep k G) (p + q + r) ≫
      eqToHom (by rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring])
    = tateCup (shiftUp A) (B ⊗ C : Rep k G) ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)
          (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫ shiftUpMap (α_ A B C).inv) ≫
        tateShiftUpδ ((A ⊗ B) ⊗ C : Rep k G) (p + (q + r)) ≫
        eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + q + r by ring]) := by
  have hcast3 : ∀ (m : ℤ) (h : p + (q + r) = m) {W : ModuleCat k}
      (w : tateCohomology (TateCohomology.shiftUp ((A ⊗ B) ⊗ C : Rep k G)) m ⟶ W),
      eqToHom (congrArg (tateCohomology (((shiftUp A) ⊗ B) ⊗ C : Rep k G)) h) ≫
          (tateCohomologyFunctor m).map
            ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
              shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
                (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫ w
        = (tateCohomologyFunctor (p + (q + r))).map
            ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
              shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
                (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
            eqToHom (congrArg
              (tateCohomology
                (TateCohomology.shiftUp ((A ⊗ B) ⊗ C : Rep k G))) h) ≫ w := by
    intro m h W w; subst h; rfl
  have hmapfoldR := tateCup_assoc_shiftUp_step_mp_rhs_master_tailR_mapfold A B C p q r
  rw [hcast3 ((p + q) + r) (by ring), reassoc_of% hmapfoldR,
    reassoc_of% (tateShiftUpδ_eqToHom ((A ⊗ B) ⊗ C : Rep k G)
      (show (p + (q + r) : ℤ) = (p + q) + r by ring))]
  simp only [eqToHom_trans]

end MpRhsMasterTailsSeam

section MpRhsMasterTails
-- (Source:) `shiftUp`/`shiftUpShortComplex` were made locally reducible here so the `.X₃`/`.X₁`
-- junction defeqs against `shiftUp _` were cheap and the junction-crossing `rw` motives stayed
-- type-correct; the toggle is gone in the port (see the PORT note at the top of the file).
-- The two tail lemmas carried all the reducibility-sensitive work; the master theorem was
-- proved outside this section (its `.X₃`-phrased statement did not elaborate under them).

-- Measured (elab-api-m5-2-1-1 SESSION 2, `#count_heartbeats`): 495661 heartbeats.  The
-- `.X₃`-phrased statement still needs the reducible attribute; its proof re-phrases the raw
-- `tateδ` occurrences to the `tateShiftUpδ` seam (`← tateShiftUpδ_eq`) so the seam-phrased
-- tail rewrites fire, at negligible added cost.  600000 covers it.
-- Both `S_R` (LHS) and `RHS'(shiftUp A) ≫ Θ` (RHS) carry the heavy
-- `shiftUp`/`shiftUpShortComplex.X₃` cup→`tateδ` defeq junctions, so their common
-- type is stated with `(shiftUpShortComplex ·).X₃` in the leading tensor factors
-- (matching M2's `S_R`) to keep the leftmost `tensorObj` unification syntactic and
-- avoid a `cokernel` colimit `whnf` blowup, and Θ's `map` codomain is phrased via
-- `(shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₃` to line up with `tateδ` syntactically.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **RIGHT master equality `S_R = RHS'(shiftUp A) ≫ Θ` for the slot-`A` upward
associativity combine** (`cup-12-5-2-1-2-2-1-1-3-2`). Packages the RIGHT-bracket
reconciliation for `tateCup_assoc_shiftUp_step_mp`: the M2 output `S_R`
(RHS of `tateCup_assoc_shiftUp_step_mp_rhs`) equals the canonical shiftUp-`A`
right-bracketed composite `RHS'(shiftUp A)` (RHS of
`IsTateCupAssoc (shiftUp A) B C p q r`, `isTateCupAssoc_iff`, written with the
`(shiftUpShortComplex A).X₃` phrasing in the leading tensor factors) postcomposed
by the SAME common target iso `Θ` used in the LEFT master equality
(`cup-12-5-2-1-2-2-1-1-3-1`).

`Θ := map (((shiftUpPairingLeft A B (A⊗B) 𝟙) ▷ C) ≫ shiftUpPairingLeft (A⊗B) C
((A⊗B)⊗C) 𝟙) ≫ tateδ (shiftUpShortComplex_shortExact ((A⊗B)⊗C)) (p+q+r) ≫ eqToHom`.

Route: fold the outer `A ⌣ (B⊗C)` `shiftUpPairingLeft` cup of `S_R` into the
canonical cup via `(tateCup_isTateCup).functorial`; reconcile the two bracket
targets `shiftUp((A⊗B)⊗C)` vs `shiftUp(A⊗(B⊗C))` via `shiftUp_assoc_left_square`
(with `associator_naturality` moving the leading associator into the
`map (α_ (shiftUp A) B C).inv` factor); bridge the `map (α_ A B C).inv` tail
against `tateδ` via `tateδ_shiftUpShortComplex_naturality`; collect `map` factors
and `eqToHom` casts. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftUp combine (RIGHT master)
theorem tateCup_assoc_shiftUp_step_mp_rhs_master (A B C : Rep k G) (p q r : ℤ) :
    ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
          (tateCohomology B q) (tateCohomology C r)).hom ≫
      tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
        (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
      tateCup (shiftUp A) (B ⊗ C : Rep k G) (shiftUp (A ⊗ (B ⊗ C) : Rep k G))
          (shiftUpPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (q + r) ≫
      TateCohomology.δ (shiftUpShortComplex_shortExact (A ⊗ (B ⊗ C) : Rep k G)) (p + (q + r)) ≫
      eqToHom (by rw [show ((p + (q + r)) + 1 : ℤ) = (p + 1) + (q + r) by ring]; rfl) ≫
      (tateCohomologyFunctor ((p + 1) + (q + r))).map
        (X := (A ⊗ (B ⊗ C) : Rep k G)) (Y := ((A ⊗ B) ⊗ C : Rep k G)) (α_ A B C).inv ≫
      eqToHom (by rw [show ((p + 1) + (q + r) : ℤ) = ((p + 1) + q) + r by ring]; rfl)) =
    ((α_ (tateCohomology ((shiftUpShortComplex A).X₃) p)
          (tateCohomology B q) (tateCohomology C r)).hom ≫
      tensorHom (𝟙 (tateCohomology ((shiftUpShortComplex A).X₃) p))
        (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
      tateCup (shiftUp A) (B ⊗ C : Rep k G) ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)
          (𝟙 ((shiftUp A) ⊗ (B ⊗ C) : Rep k G)) p (q + r) ≫
      (tateCohomologyFunctor (p + (q + r))).map (α_ (shiftUp A) B C).inv ≫
      eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])) ≫
    (tateCohomologyFunctor ((p + q) + r)).map
        ((shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
          shiftUpPairingLeft (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
      TateCohomology.δ (shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C : Rep k G)) (p + q + r) ≫
      eqToHom (show tateCohomology (shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₁ (p + q + r + 1)
            = tateCohomology (shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₁ ((p + 1) + q + r) by
          rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]) := by
  -- Both sides share the prefix `(α_ …).hom ≫ (𝟙 ⊗ cupBC)`; after right-associating,
  -- the two tails are reconciled by the reducible-section tail lemmas above (which carry
  -- all the `shiftUp`/`.X₃` junction-crossing rewrites).  This theorem lives in the
  -- reducible section so the outer `rw` motive stays type-correct across the
  -- cup→`tateδ` junction.
  simp only [Category.assoc]
  rw [← tateShiftUpδ_eq (A ⊗ (B ⊗ C) : Rep k G) (p + (q + r)),
    ← tateShiftUpδ_eq ((A ⊗ B) ⊗ C : Rep k G) (p + q + r),
    tateCup_assoc_shiftUp_step_mp_rhs_master_tailL A B C p q r,
    tateCup_assoc_shiftUp_step_mp_rhs_master_tailR A B C p q r]

end MpRhsMasterTails

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Reusable first-slot `shiftDown` transport for `tateCup`** (`cup-12-5-3-2`
support). The shift-DOWN dual of `tateCup_shiftUp_delta_left`: instantiates
`IsTateCup.delta_left` (`tateCup_isTateCup`) at the first-slot shift-down short
exact sequence `0 → shiftDown A → Ind_G A → A → 0`, for an arbitrary pairing
`φ : A ⊗ B ⟶ C` (no sign, per `delta_left`). Packaged so the associativity
assembly (slot `B`, downward) can reuse it for both the inner `B ⌣ C` cup and the
outer `(A⊗B) ⌣ C` cup. No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left); foundations:dim-shift -/
theorem tateCup_shiftDown_delta_left (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom
          (TateCohomology.δ (shiftDownShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q)) ≫
        tateCup (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
          (p + 1) q =
      tateCup A B C φ p q ≫
        TateCohomology.δ (shiftDownShortComplex_shortExact C) (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := by
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_left
    (shiftDownShortComplex_shortExact A) (shiftDownShortComplex_shortExact C) B
    (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      (shiftDown_ladder_left_f A B C φ).symm)
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
      shiftDown_ladder_left_g A B C φ) p q
  exact hFd

lemma smul_tensorHom_id_local {D : Type*} [Category D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {X Y Z : D} (c : k) (f : X ⟶ Y) :
    MonoidalCategory.tensorHom (c • f) (𝟙 Z)
      = c • MonoidalCategory.tensorHom f (𝟙 Z) := by
  rw [tensorHom_id, MonoidalLinear.smul_whiskerRight, tensorHom_id]

section ShiftMidUpHelper

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **LHS-bracketing `E`-transport helper for the middle-slot upward step**
(`cup-12-5-3-1-2`). Computes `E ≫ LHS`, where
`E := (𝟙 (Ĥ^p A) ⊗ₘ tateδ (shiftUpShortComplex_shortExact B) q) ⊗ₘ 𝟙 (Ĥ^r C)`
and `LHS` is the left-hand side of `IsTateCupAssoc A B C p (q+1) r`
(`isTateCupAssoc_iff`), reducing it to `(-1)^p` times the fully `shiftUp`-transported
left-bracketed composite (shift on the outer `(A⊗B)⊗C` target).

Proof: tensor interchange (`tensorHom_comp_tensorHom`, `Category.comp_id`) exposes
the inner `(𝟙 ⊗ₘ tateδ hSB q) ≫ tateCup A B (A⊗B) 𝟙 p (q+1)`, rewritten by
`tateCup_shiftUp_delta_right A B (A⊗B) 𝟙 p q` (one `(-1)^p`, landing the shift on
the `(A⊗B)` slot); after a degree cast `(p+(q+1)) = (p+q)+1` (via the local
`hcast` naturality of the outer cup across the `eqToHom`),
`tateCup_shiftUp_delta_left (A⊗B) C _ 𝟙 (p+q) r` applies to the outer cup (no
sign), moving the shift to the outer `((A⊗B)⊗C)` target. Consumed together with the
sibling `cup-12-5-3-1-3` by `isTateCupAssoc_shift_mid_up` via
`shiftUp_assoc_mid_square` and `ih A (shiftUp B) C`. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (up), LHS
theorem tateCup_shift_mid_up_lhs (p q r : ℤ) (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact B) q))
        (𝟙 (tateCohomology C r))) ≫
      ((MonoidalCategory.tensorHom
          (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p (q + 1))
          (𝟙 (tateCohomology C r))) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + (q + 1)) r)
      = ((-1 : k) ^ p.natAbs) •
        (MonoidalCategory.tensorHom
            (tateCup A (TateCohomology.shiftUp B) (TateCohomology.shiftUp (A ⊗ B))
              (shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
            (𝟙 (tateCohomology C r)) ≫
          tateCup (TateCohomology.shiftUp (A ⊗ B)) C (TateCohomology.shiftUp ((A ⊗ B) ⊗ C))
              (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
            TateCohomology.δ
                (TateCohomology.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
              eqToHom (by
                rw [show (p + q + r + 1 : ℤ) = p + (q + 1) + r from by ring]; rfl)) := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    tateCup_shiftUp_delta_right A B (A ⊗ B) (𝟙 (A ⊗ B)) p q,
    smul_tensorHom_id_local, Linear.smul_comp]
  have hcast : ∀ (d : ℤ) (h : (p + q) + 1 = d),
      (eqToHom (congrArg (tateCohomology (A ⊗ B)) h) ▷
          tateCohomology C r) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) d r =
      tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) ((p + q) + 1) r ≫
        eqToHom (congrArg (tateCohomology ((A ⊗ B) ⊗ C)) (by rw [h])) := by
    intro d h; subst h; simp
  rw [tensorHom_id, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, hcast (p + (q + 1)) (by ring), ← tensorHom_id, ← tensorHom_id,
    ← Category.assoc (MonoidalCategory.tensorHom
      (TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact (A ⊗ B)) (p + q))
      (𝟙 (tateCohomology C r))),
    tateCup_shiftUp_delta_left (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r]
  simp only [Category.assoc, eqToHom_trans]

end ShiftMidUpHelper

section ShiftLeftUpHelper

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **LHS-bracketing `E`-transport helper for the first-slot upward step**
(`cup-12-5-2-1-2-2-2-1`). The first-slot analogue of `tateCup_shift_mid_up_lhs`:
computes `E ≫ LHS`, where
`E := (tateδ (shiftUpShortComplex_shortExact A) p ⊗ₘ 𝟙 (Ĥ^q B)) ⊗ₘ 𝟙 (Ĥ^r C)`
and `LHS` is the left-hand side of `IsTateCupAssoc A B C (p+1) q r`
(`isTateCupAssoc_iff`), reducing it to the fully `shiftUp`-transported left-bracketed
composite (shift on the outer `(A⊗B)⊗C` target). Unlike the middle slot (which uses
`delta_right` and carries a `(-1)^p` sign), the first-slot step uses
`tateCup_shiftUp_delta_left` for BOTH cups, so there is **no sign**.

The RHS domain is written with a leading `eqToHom` bridge
`(shiftUpShortComplex A).X₃ = shiftUp A` (`congrArg`, defeq-free) so that both sides
of the equation share the syntactic domain `Ĥ^p (shiftUpShortComplex A).X₃ ⊗ …`.
Without this bridge, unifying the leftmost tensor factor `(shiftUpShortComplex A).X₃
=?= shiftUp A` forces a full `cokernel` colimit `whnf` inside the ModuleCat monoidal
`tensorObj` and the *statement itself* fails to elaborate (deterministic timeout) —
a leftmost-position pathology absent in the middle slot, whose mismatch sits in the
second tensor factor. The bridge is provably the identity (`eqToHom_refl`), so it is
absorbed by the closing `simp`.

Proof: exactly the `tateCup_shift_mid_up_lhs` tactic flow, first-slot variant
(`tateCup_shiftUp_delta_left` on both cups, no `smul`). Consumed together with the
sibling `cup-12-5-2-1-2-2-2-2` by `tateCup_assoc_shiftUp_step_mpr`. No added
hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A dim shift (up), LHS
theorem tateCup_shift_left_up_lhs (p q r : ℤ) (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (MonoidalCategory.tensorHom
          (TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact A) p)
          (𝟙 (tateCohomology B q)))
        (𝟙 (tateCohomology C r))) ≫
      ((MonoidalCategory.tensorHom
          (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) (p + 1) q)
          (𝟙 (tateCohomology C r))) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) ((p + 1) + q) r)
      = eqToHom (congrArg
          (fun M : Rep k G =>
            MonoidalCategory.tensorObj
              (MonoidalCategory.tensorObj
                (tateCohomology M p) (tateCohomology B q))
              (tateCohomology C r))
          (rfl : (TateCohomology.shiftUpShortComplex A).X₃ = TateCohomology.shiftUp A)) ≫
        (MonoidalCategory.tensorHom
            (tateCup (TateCohomology.shiftUp A) B (TateCohomology.shiftUp (A ⊗ B))
              (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) p q)
            (𝟙 (tateCohomology C r)) ≫
          tateCup (TateCohomology.shiftUp (A ⊗ B)) C (TateCohomology.shiftUp ((A ⊗ B) ⊗ C))
              (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r ≫
            TateCohomology.δ
                (TateCohomology.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
              eqToHom (by
                rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]; rfl)) := by
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    tateCup_shiftUp_delta_left A B (A ⊗ B) (𝟙 (A ⊗ B)) p q]
  have hcast : ∀ (d : ℤ) (h : (p + q) + 1 = d),
      (eqToHom (congrArg (tateCohomology (A ⊗ B)) h) ▷
          tateCohomology C r) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) d r =
      tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) ((p + q) + 1) r ≫
        eqToHom (congrArg (tateCohomology ((A ⊗ B) ⊗ C)) (by rw [h])) := by
    intro d h; subst h; simp
  rw [tensorHom_id, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    hcast ((p + 1) + q) (by ring), ← tensorHom_id, ← tensorHom_id,
    ← Category.assoc (MonoidalCategory.tensorHom
      (TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact (A ⊗ B)) (p + q))
      (𝟙 (tateCohomology C r))),
    tateCup_shiftUp_delta_left (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end ShiftLeftUpHelper

section ShiftLeftUpMasterFold
-- The two `shiftUpPairingLeft`-cup folds are proven here with `shiftUp` OPAQUE.
-- Making `shiftUp` `reducible` (needed for the *statement* of the master theorem
-- below) forces `whnf` to unfold the huge `shiftUp A ⊗ B` cokernel-tensor objects
-- during the `functorial`/`rw [Functor.map_id]` bookkeeping, which times out.
-- Keeping `shiftUp` opaque here (with `(… : Rep k G)` ascriptions to fix the
-- `TensorProduct`-vs-Rep `⊗` ambiguity) keeps that bookkeeping cheap; the master
-- theorem then just `rw`s with these two equations (a syntactic match, cheap even
-- with `shiftUp` reducible).
-- Measured (elab-api-m5-2, `#count_heartbeats`): 389k heartbeats.  The residual cost is
-- the shiftUp cokernel-tensor `whnf` on the first-slot type during the `functorial`
-- bookkeeping (ELABORATION.md 13 nested-tensor whnf, here on a single `shiftUp A ⊗ B`);
-- no seam lemma exists for `shiftUp`.  400000 is the policy default ceiling.
-- MEASURED (hygiene-heartbeats-27-2): fails at 200000, passes at 400000. The inner
-- `shiftUp A ⌣ B` cup-fold type carries the first-slot `shiftUp` cokernel defeq; the
-- residual `whnf` just exceeds the default ceiling. Not covered by TRANSPORT-API.md.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- Inner `A ⌣ B` cup fold used by `tateCup_shift_left_up_lhs_master`. -/
theorem tateCup_shift_left_up_master_foldInner (p q : ℤ) (A B : Rep k G) :
      tateCup (TateCohomology.shiftUp A) B (TateCohomology.shiftUp (A ⊗ B))
          (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) p q
        = tateCup (TateCohomology.shiftUp A) B ((TateCohomology.shiftUp A ⊗ B : Rep k G))
            (𝟙 ((TateCohomology.shiftUp A ⊗ B : Rep k G))) p q ≫
          (tateCohomologyFunctor (p + q)).map
            (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have h := hcup.functorial
    (A := TateCohomology.shiftUp A) (B := B)
    (C := (TateCohomology.shiftUp A ⊗ B : Rep k G))
    (A' := TateCohomology.shiftUp A) (B' := B) (C' := TateCohomology.shiftUp (A ⊗ B))
    (𝟙 (TateCohomology.shiftUp A)) (𝟙 B)
    (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)))
    (𝟙 ((TateCohomology.shiftUp A ⊗ B : Rep k G)))
    (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)))
    (by rw [MonoidalCategory.id_tensorHom_id]) p q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
  exact h

open TateCohomology CategoryTheory.MonoidalCategory in
/-- Outer `(A⊗B) ⌣ C` cup fold used by `tateCup_shift_left_up_lhs_master`,
collecting the two `map` factors into `Θ`'s single `map`. -/
theorem tateCup_shift_left_up_master_foldOuter (p q r : ℤ) (A B C : Rep k G) :
      tensorHom
          ((tateCohomologyFunctor (p + q)).map
            (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))))
          (𝟙 (tateCohomology C r)) ≫
        tateCup (TateCohomology.shiftUp (A ⊗ B)) C (TateCohomology.shiftUp ((A ⊗ B) ⊗ C))
          (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) (p + q) r
        = tateCup ((TateCohomology.shiftUp A ⊗ B : Rep k G)) C
            (((TateCohomology.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G))
            (𝟙 (((TateCohomology.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G))) (p + q) r ≫
          (tateCohomologyFunctor (p + q + r)).map
            ((shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) ▷ C) ≫
              shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have h := hcup.functorial
    (A := (TateCohomology.shiftUp A ⊗ B : Rep k G)) (B := C)
    (C := ((TateCohomology.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G))
    (A' := TateCohomology.shiftUp (A ⊗ B)) (B' := C)
    (C' := TateCohomology.shiftUp ((A ⊗ B) ⊗ C))
    (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) (𝟙 C)
    ((shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) ▷ C) ≫
      shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
    (𝟙 (((TateCohomology.shiftUp A ⊗ B : Rep k G) ⊗ C : Rep k G)))
    (shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
    (by rw [MonoidalCategory.tensorHom_id, Category.id_comp]) (p + q) r
  rw [CategoryTheory.Functor.map_id] at h
  exact h

open CategoryTheory.MonoidalCategory in
/-- Abstract monoidal assembly step for `tateCup_shift_left_up_lhs_master`.
Holds in any monoidal category, with the `tateδ`-tail `t` abstracted as a single
opaque morphism (so instantiating it never forces `whnf` through the `tateδ`
junction) and the two cup folds supplied in exactly the shape produced by
`tateCup_shift_left_up_master_foldInner` (`H1`) and `…_foldOuter` (`H2`); the
right-whiskering by `𝟙 Rr` is performed here inside the abstract lemma so the
master theorem needs no `shiftUp`-heavy `rw`. -/
theorem tateCup_shift_left_up_master_assemble
    {𝒞 : Type*} [CategoryTheory.Category 𝒞] [CategoryTheory.MonoidalCategory 𝒞]
    {P Q P' Rr S S' T : 𝒞}
    (a : P ⟶ Q) (a' : P ⟶ P') (ma : P' ⟶ Q)
    (Y : Q ⊗ Rr ⟶ S) (Y' : P' ⊗ Rr ⟶ S') (m : S' ⟶ S) (t : S ⟶ T)
    (H1 : a = a' ≫ ma)
    (H2 : tensorHom ma (𝟙 Rr) ≫ Y = Y' ≫ m) :
    tensorHom a (𝟙 Rr) ≫ Y ≫ t = (tensorHom a' (𝟙 Rr) ≫ Y') ≫ m ≫ t := by
  rw [H1,
    show tensorHom (a' ≫ ma) (𝟙 Rr)
        = tensorHom a' (𝟙 Rr) ≫ tensorHom ma (𝟙 Rr) from by
      simp only [tensorHom_id, comp_whiskerRight],
    Category.assoc, ← Category.assoc (tensorHom ma (𝟙 Rr)), H2]
  simp only [Category.assoc]

end ShiftLeftUpMasterFold

section ShiftLeftUpMasterHelper
-- **LEFT master bracket equality for the slot-A upward step**
-- (`cup-12-5-2-1-2-2-1-1-3-1`), consumed by `tateCup_assoc_shift_left_up_core_lhs`
-- (`rw`) and `tateCup_assoc_shiftUp_step_mp` (`have hLm`) in `TateAssocShiftUpB`.
--
-- Mathematical content (`S_L = LHS'(shiftUp A) ≫ Θ`): fold each `shiftUpPairingLeft`
-- cup of `S_L` to the canonical `𝟙`-pairing cup postcomposed by
-- `map (shiftUpPairingLeft …)` via `(tateCup_isTateCup).functorial`
-- (`…_foldInner` / `…_foldOuter`), then assemble the two folds + the `tateδ`-tail
-- with the abstract monoidal step `tateCup_shift_left_up_master_assemble`. No added
-- hypotheses.  `Θ = (tateCohomologyFunctor …).map ((shiftUpPairingLeft ▷ C) ≫`
-- `shiftUpPairingLeft) ≫ tateδ (shiftUpSES ((A⊗B)⊗C)) ≫ eqToHom`.
--
-- PERF (elab-api-m5-2-1-2): this is stated as a `def` (proof term with an
-- **inferred** type), *not* a `theorem` with a written equality signature.
-- MEASURED: the written-signature form costs ~4.61M heartbeats — an intrinsic
-- `tateCohomology (shiftUp …)` instance-`whnf` (`Rep.hV1`/`Rep.V`/`Rep.ρ` →
-- `cokernel`/`colimit`) forced while type-checking the seven `shiftUp`-object
-- occurrences of the written statement; this cost is present at *both* default and
-- `[local reducible] shiftUp` transparency (ELABORATION.md 13, meta-rule: genuine
-- cost, not a loop), so no reducibility toggle or budget bump below 4.6M helps.
-- Inferring the type from `assemble … foldInner foldOuter` builds the identical
-- equality by *substitution* into the (already-elaborated, cheap) fold/assemble
-- lemma types, so the intrinsic statement `whnf` never runs.  The resulting `def`
-- has exactly the master equality as its type and is `rw`/`have`-consumed by the
-- two `TateAssocShiftUpB` sites unchanged.
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot A dim shift (up), LEFT master
-- MEASURED (elab-api-m5-2-1-2): 1475 heartbeats (was 4610808 as a written-signature
-- `theorem`); no `maxHeartbeats` override needed.
-- PORT (port-cup-l16-1): `linter.defProp` asks for `theorem`, which needs the written statement
-- (the 4.6M-heartbeat elaboration measured above) and would change the declaration's
-- signature; the inferred-type `def` is kept verbatim and the linter silenced on it alone.
set_option linter.defProp false in
noncomputable def tateCup_shift_left_up_lhs_master (p q r : ℤ) (A B C : Rep k G) :=
  tateCup_shift_left_up_master_assemble _ _ _ _ _ _
    (TateCohomology.δ
        (TateCohomology.shiftUpShortComplex_shortExact ((A ⊗ B) ⊗ C)) (p + q + r) ≫
      eqToHom (show tateCohomology (TateCohomology.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₁
              (p + q + r + 1)
            = tateCohomology (TateCohomology.shiftUpShortComplex ((A ⊗ B) ⊗ C)).X₁
              ((p + 1) + q + r) by
          rw [show (p + q + r + 1 : ℤ) = (p + 1) + q + r from by ring]))
    (tateCup_shift_left_up_master_foldInner p q A B)
    (tateCup_shift_left_up_master_foldOuter p q r A B C)

end ShiftLeftUpMasterHelper
/-- Right-cancel an isomorphism postcomposition, with `Θ` abstracted so the
`inv Θ` bookkeeping never triggers a `whnf` on the concrete (giant) composite
target iso. Perf helper for the slot-`A` shiftUp associativity combine. -/
private theorem cancel_iso_postcomp {𝒞 : Type*} [Category 𝒞] {W X Y : 𝒞}
    (Θ : X ⟶ Y) [IsIso Θ] {f g : W ⟶ X} (h : f ≫ Θ = g ≫ Θ) : f = g := by
  have h' := congrArg (fun t => t ≫ inv Θ) h
  simpa using h'


end groupCohomology
