/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TransportApi

/-!
# Slot-A `shiftDown` machinery on the transport API (`CFT/Cup/TateAssocSlotA.lean`)

This module is the transport-API migration of the slot-A `shiftDown` seam
machinery formerly carried in `CFT/Cup/TateAssocZero.lean` (which the migration
retires; see `tasks/sources/TRANSPORT-API.md` migration map and
`tasks/sources/ELABORATION.md` technique 1).  It imports **only**
`CFT.Cup.TransportApi` — it does **not** import `TateAssocZero`, so it depends on
none of the legacy over-budget copies and can serve as their single replacement.

The `.X₁`/`.X₃` short-complex projection junction
(`shiftDown A = (shiftDownShortComplex A).X₁`) — the semireducible defeq that
forced the `1.6M`/`16M`-heartbeat overrides in the legacy module — is owned
**once**, in the seam `δ`-naturality lemma `tateShiftDownδ_naturality` below,
whose proof is the sole place a raw `tateδ` naturality square is crossed.  Every
downstream bridge identity is then re-proved purely over the sealed
`@[irreducible]` seam symbols `tateShiftDownδ` / `tateDegCast`
(`CFT/Cup/TransportApi.lean`), so no downstream statement or proof ever `whnf`s
the junction and every lemma elaborates under the **default** heartbeats.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteTateAssocSlotA : Fintype G := Fintype.ofFinite G

/-! ## Seam-level transport helpers (own the junction defeq once) -/

-- blueprint.tex foundations:tate-les (Thm. 1.12): `δ` is natural, in seam form.
-- This is the ONE place the `.X₁`/`.X₃` short-complex junction is crossed: the
-- proof unfolds `tateShiftDownδ` to the raw `tateδ` and applies
-- `Foundations.tateδ_naturality` to `shiftDownShortComplexMap f`
-- (`τ₁ = shiftDownMap f`, `τ₃ = f`).  All downstream bridges use this lemma over
-- the sealed seam symbol and never re-`whnf` the junction (ELABORATION.md 1).
/-- **Seam `δ`-naturality.** The Tate connecting map of the shift-down SES,
packaged as `tateShiftDownδ`, is natural across a `G`-module map `f : A ⟶ B`:
its source-side transport is `shiftDownMap f`.  Owns the `.X₁`/`.X₃` junction
defeq once. No added hypotheses. -/
@[reassoc]
theorem tateShiftDownδ_naturality {A B : Rep k G} (f : A ⟶ B) (n : ℤ) :
    (tateCohomologyFunctor n).map f ≫ tateShiftDownδ B n
      = tateShiftDownδ A n
        ≫ (tateCohomologyFunctor (n + 1)).map (shiftDownMap f) := by
  -- Mathlib's `δ` naturality at the shift-down ladder `shiftDownShortComplexMap f` (an
  -- `implicit_reducible` record, so `τ₁ = shiftDownMap f` and `τ₃ = f` are seen directly).
  rw [tateShiftDownδ_eq, tateShiftDownδ_eq]
  exact (TateCohomology.δ_naturality (CFT.Foundations.shiftDownShortComplex_shortExact A)
    (CFT.Foundations.shiftDownShortComplex_shortExact B) (shiftDownShortComplexMap f) n).symm

-- blueprint.tex foundations:dim-shift: the shift-down connecting map is an iso.
-- SEAM-LEVEL IsIso (ELABORATION.md technique 1 applied to `IsIso`): proven ONCE
-- for a GENERIC `A`, so `whnf`/`isDefEq` never touches a nested-tensor object.
-- Downstream (e.g. slot-A step_mpr/step_mp) obtains `IsIso (tateShiftDownδ
-- ((A⊗B)⊗C) n)` by APPLYING this lemma at `A := (A⊗B)⊗C` (pure substitution, no
-- reduction), instead of re-deriving it via `isIso_tateδ_of_acyclic_middle` at the
-- 6-factor object — which re-crosses the junction over the nested `ShortComplex`
-- and `whnf`-times-out at 800k (MEASURED, ELABORATION.md nested-tensor technique).
/-- **Seam-level `δ`-iso.** The Tate connecting map of the shift-down SES,
packaged as `tateShiftDownδ`, is an isomorphism `Ĥⁿ(A) ≅ Ĥⁿ⁺¹(shiftDown A)`: the
middle term `Ind_G(A)` is Tate-acyclic (`isZero_tateCohomology_ind_full`), so
`isIso_tateδ_of_acyclic_middle` applies.  Stated generically so consumers apply it
at any object (including nested tensors) without a nested-tensor `whnf`. -/
theorem isIso_tateShiftDownδ (A : Rep k G) (n : ℤ) : IsIso (tateShiftDownδ A n) := by
  have hS := CFT.Foundations.shiftDownShortComplex_shortExact A
  rw [tateShiftDownδ_eq]
  exact isIso_tateδ_of_acyclic_middle hS
    (fun m => CFT.Foundations.isZero_tateCohomology_ind_full A m) n

-- Degree-cast naturality: `tateDegCast` commutes past any `map f` by relabeling
-- the source/target degree.  Pure `eqToHom` naturality (proof by `subst`).
/-- **`tateDegCast` naturality.** A degree cast commutes past `map f`. -/
@[reassoc]
theorem tateDegCast_map {X Y : Rep k G} (f : X ⟶ Y) {a b : ℤ} (h : a = b) :
    (tateCohomologyFunctor a).map f ≫ tateDegCast Y h
      = tateDegCast X h ≫ (tateCohomologyFunctor b).map f := by
  subst h
  rw [tateDegCast_refl, tateDegCast_refl, Category.comp_id, Category.id_comp]

-- `tateDegCast` commutes with the `δ`-seam: casting the domain degree by `a = b`
-- and then applying `tateShiftDownδ` at `b` equals applying it at `a` and casting
-- the codomain by `a + 1 = b + 1`.  Pure degree bookkeeping (proof by `subst`).
/-- **`tateDegCast`/`δ`-seam commutation.** -/
@[reassoc]
theorem tateDegCast_tateShiftDownδ (X : Rep k G) {a b : ℤ} (h : a = b) :
    tateDegCast X h ≫ tateShiftDownδ X b
      = tateShiftDownδ X a
        ≫ tateDegCast (CFT.Foundations.shiftDown X) (show a + 1 = b + 1 by rw [h]) := by
  subst h
  rw [tateDegCast_refl, tateDegCast_refl, Category.id_comp, Category.comp_id]

/-! ## First-slot canonical cup `shiftDown` `δ`-transport (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left) + (i) (functorial).
-- Migrated port of the legacy `tateδ_tateCup_shiftDown_left`: the STATEMENT is
-- carried over the seam symbols `tateShiftDownδ` / `tateDegCast`, and the proof is
-- the legacy `IsTateCup.delta_left`/`functorial` argument replayed after unfolding
-- the seam symbols to their raw form.  Elaborates under default heartbeats.
/-- **Seam-form first-slot `shiftDown` cup transport.** Push the first-slot
shift-down connecting map (as `tateShiftDownδ`) through the canonical cup, landing
in the clean `shiftDown` form. No added hypotheses. -/
theorem tateShiftDownδ_tateCup_left (A B : Rep k G) (p q : ℤ) :
    tensorHom (tateShiftDownδ A p) (𝟙 (tateCohomology B q)) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown A ⊗ B) (𝟙 (CFT.Foundations.shiftDown A ⊗ B)) (p + 1) q ≫
          (tateCohomologyFunctor ((p + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)))
      = tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p q ≫
          tateShiftDownδ (A ⊗ B) (p + q) ≫
          tateDegCast (CFT.Foundations.shiftDown (A ⊗ B : Rep k G))
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring) := by
  -- Fold the pairing `shiftDownPairingLeft` into the cup (`tateCup_comp_map`), then this is the
  -- first-slot seam transport `tateCup_delta_left_seam` at the shift-down sequences of `A` and
  -- `A ⊗ B` (both `implicit_reducible`, so `X₁ = shiftDown _` and `f = kernel.ι _` are seen
  -- directly); its two ladder hypotheses are `shiftDown_ladder_left_f`/`_g` at `φ = 𝟙`.
  rw [tateCup_comp_map, Category.id_comp, tateShiftDownδ_eq, tateShiftDownδ_eq]
  refine tateCup_delta_left_seam (CFT.Foundations.shiftDownShortComplex_shortExact A)
    (CFT.Foundations.shiftDownShortComplex_shortExact (A ⊗ B : Rep k G)) B
    (indPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (shiftDownPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ B : Rep k G)) ?_ ?_ p q
  · rw [MonoidalCategory.tensorHom_id]
    exact (shiftDown_ladder_left_f A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))).symm
  · rw [MonoidalCategory.tensorHom_id]
    exact shiftDown_ladder_left_g A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))

/-! ## Slot-A backward (`mpr`) step transports (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr),
-- right-bracketing transport.  Migrated port of the legacy 4M-heartbeat block
-- `tateCup_assoc_shiftDown_step_mpr_rhs`, re-proved directly over the seam symbols
-- (via `tateShiftDownδ_tateCup_left`): commute the first-slot `δ` past the
-- associator (`associator_naturality`) and fold the single `A ⌥ (B ⊗ C)` cup.
-- Elaborates under default heartbeats (no override) — TRANSPORT-API.md (F′).
/-- **RHS (right-bracketing) first-slot `shiftDown` transport (seam form)** for the
backward slot-A associativity step. Faithful migration of
`tateCup_assoc_shiftDown_step_mpr_rhs`. No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mpr_rhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom
        (tensorHom (tateShiftDownδ A (p - 1)) (𝟙 (tateCohomology B q)))
        (𝟙 (tateCohomology C r)) ≫
      (α_ (tateCohomology (CFT.Foundations.shiftDown A) ((p - 1) + 1))
          (tateCohomology B q) (tateCohomology C r)).hom ≫
      tensorHom (𝟙 (tateCohomology (CFT.Foundations.shiftDown A) ((p - 1) + 1)))
        (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
      tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) (B ⊗ C)
          (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))
          (𝟙 (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))) ((p - 1) + 1) (q + r) ≫
      (tateCohomologyFunctor (((p - 1) + 1) + (q + r))).map
        (shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))))
    =
      (α_ (tateCohomology A (p - 1))
          (tateCohomology B q) (tateCohomology C r)).hom ≫
      tensorHom (𝟙 (tateCohomology A (p - 1)))
        (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
      tateCup (k := k) (G := G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) (p - 1) (q + r) ≫
      tateShiftDownδ (A ⊗ (B ⊗ C)) ((p - 1) + (q + r)) ≫
      tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
        (show (((p - 1) + (q + r)) + 1 : ℤ) = ((p - 1) + 1) + (q + r) by ring) := by
  have hkey := tateShiftDownδ_tateCup_left A (B ⊗ C) (p - 1) (q + r)
  rw [← hkey, ← Category.assoc, MonoidalCategory.associator_naturality]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr),
-- RHS associator δ-naturality bridge.  Migrated port of the legacy 1.6M-heartbeat
-- block `tateCup_assoc_shiftDown_step_mpr_rhs_associator_bridge`, re-proved DIRECTLY
-- over the seam symbols: the identity is `tateShiftDownδ_naturality` at
-- `(α_ A B C).inv` with `tateDegCast` bookkeeping (`tateDegCast_map`,
-- `tateDegCast_tateShiftDownδ`, `tateDegCast_trans`).  No `exact` against the legacy
-- copy — the `.X₁`/`.X₃` junction is owned once in `tateShiftDownδ_naturality` and
-- never re-crossed here.  Elaborates under default heartbeats.
/-- **RHS associator `δ`-naturality bridge (seam form)** for the slot-A backward
assembly. Reconciles the RIGHT-bracketing A-side target connecting map (over
`(A⊗B)⊗C`) with the one used by the RHS transport (over `A⊗(B⊗C)`), differing by
the associator via `shiftDownMap (α_ A B C).inv`. Faithful migration of
`tateCup_assoc_shiftDown_step_mpr_rhs_associator_bridge`. No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mpr_rhs_associator_bridge
    (A B C : Rep k G) (p q r : ℤ) :
    (tateCohomologyFunctor ((p - 1) + (q + r))).map (α_ A B C).inv
        ≫ tateDegCast ((A ⊗ B) ⊗ C : Rep k G)
            (show ((p - 1) + (q + r) : ℤ) = ((p - 1) + q) + r by ring)
        ≫ tateShiftDownδ ((A ⊗ B) ⊗ C) (((p - 1) + q) + r)
        ≫ tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
            (show ((((p - 1) + q) + r) + 1 : ℤ) = ((p - 1) + 1) + (q + r) by ring)
      = tateShiftDownδ (A ⊗ (B ⊗ C)) ((p - 1) + (q + r))
        ≫ (tateCohomologyFunctor (((p - 1) + (q + r)) + 1)).map
            (shiftDownMap (α_ A B C).inv)
        ≫ tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
            (show (((p - 1) + (q + r)) + 1 : ℤ) = ((p - 1) + 1) + (q + r) by ring) := by
  rw [tateDegCast_map_assoc, tateShiftDownδ_naturality_assoc,
    tateDegCast_tateShiftDownδ_assoc, ← tateDegCast_map_assoc, tateDegCast_trans]

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr),
-- RHS δ-bridge tail.  Migrated port of the legacy 16M-heartbeat block
-- `tateCup_assoc_shiftDown_step_mpr_rhs_deltaBridge_tail`, re-proved DIRECTLY over
-- the seam symbols by the same naturality + degree-cast bookkeeping.  Both sides are
-- normalised to `tateShiftDownδ ≫ map (shiftDownMap (α_ A B C).inv) ≫ tateDegCast`
-- (the RHS carries an extra leading degree cast, folded via `← tateDegCast_map` +
-- `tateDegCast_trans`).  No `exact` against the legacy copy; junction owned once.
-- Elaborates under default heartbeats.
/-- **δ-bridge tail identity (seam form)** for the slot-A backward RHS transport.
Faithful migration of `tateCup_assoc_shiftDown_step_mpr_rhs_deltaBridge_tail`.
No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mpr_rhs_deltaBridge_tail
    (A B C : Rep k G) (p q r : ℤ) :
    (tateCohomologyFunctor (p - 1 + (q + r))).map (α_ A B C).inv ≫
        tateDegCast ((A ⊗ B) ⊗ C : Rep k G)
          (show (p - 1 + (q + r) : ℤ) = p - 1 + q + r by ring) ≫
        tateShiftDownδ ((A ⊗ B) ⊗ C) (p - 1 + q + r) ≫
        tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (show (p - 1 + q + r + 1 : ℤ) = (p - 1 + q + 1) + r by ring)
      = tateShiftDownδ (A ⊗ (B ⊗ C)) ((p - 1) + (q + r)) ≫
        tateDegCast (CFT.Foundations.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (show (((p - 1) + (q + r)) + 1 : ℤ) = ((p - 1) + 1) + (q + r) by ring) ≫
        (tateCohomologyFunctor (((p - 1) + 1) + (q + r))).map
          (shiftDownMap (α_ A B C).inv) ≫
        tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (show ((((p - 1) + 1) + (q + r)) : ℤ) = (((p - 1) + q) + 1) + r by ring) := by
  conv_lhs => rw [tateDegCast_map_assoc, tateShiftDownδ_naturality_assoc,
    tateDegCast_tateShiftDownδ_assoc, ← tateDegCast_map_assoc, tateDegCast_trans]
  conv_rhs => rw [← tateDegCast_map_assoc, tateDegCast_trans]

/-! ## Slot-A associativity predicate + `shiftDown`-core reconciliation (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity (predicate form).
-- Seam-named copy of the legacy `IsTateCupAssoc` (TateAssocZero:114), identical
-- mathematical content; distinct name avoids the coexistence namespace clash with
-- the still-present `TateAssocZero` copy (elab-api-m3-3 reconciles them — they are
-- definitionally the same `Eq`).
/-- **Tate cup associativity predicate (seam form).** Faithful restatement of the
`tateCup_assoc` equation as a `Prop`; identical content to the legacy
`IsTateCupAssoc`. No added hypotheses. -/
def IsTateCupAssoc (A B C : Rep k G) (p q r : ℤ) : Prop :=
    MonoidalCategory.tensorHom
        (tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p q) (𝟙 (tateCohomology C r)) ≫
        tateCup (k := k) (G := G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r =
      (α_ (tateCohomology A p) (tateCohomology B q) (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (k := k) (G := G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])

/-- `IsTateCupAssoc` unfolds to its defining equation (definitional). -/
theorem isTateCupAssoc_iff (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k := k) (G := G) A B C p q r ↔
      (MonoidalCategory.tensorHom
          (tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p q) (𝟙 (tateCohomology C r)) ≫
          tateCup (k := k) (G := G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r =
        (α_ (tateCohomology A p) (tateCohomology B q) (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
          tateCup (k := k) (G := G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r) ≫
          (tateCohomologyFunctor (p + (q + r))).map (α_ A B C).inv ≫
          eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring])) :=
  Iff.rfl

-- The 4M-heartbeat legacy override drops to ≤800k here because the statement is
-- carried over the `tateBracketComposite_lhs/_rhs` API wrappers (junction sealed);
-- the residual cost is the nested-cup `whnf` in the `hOuterL`/`hFold2` functorial
-- folds (ELABORATION.md 1; TRANSPORT-API.md).
-- PORT (port-cup-l14-1): the source's `set_option maxHeartbeats 600000 in` is dead in this
-- repository (MEASURED: `lake build CFT.Cup.TateAssocSlotA` green at the default budget), so it
-- was removed (TechDebt.md §20: a core `set_option … in` declares a seam; compile without it first).
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr),
-- shiftDown-side core reconciliation.  Seam-form migration of the legacy 4M-heartbeat
-- block `tateCup_assoc_shiftDown_core` (TateAssocZero:610): STATEMENT carried over the
-- `tateBracketComposite_lhs/_rhs` API wrappers (which are the migrated core_lhs/_rhs,
-- with the inline cast as `tateDegCast`), proof body replayed after unfolding the
-- wrappers and re-exposing the `eqToHom` form (`tateDegCast_eq_eqToHom`).
/-- **shiftDown-side associativity core (seam form).** The two transported first-slot
`shiftDown A` bracketing composites (`tateBracketComposite_lhs`/`_rhs`) agree given the
`shiftDown A` associativity input.  Faithful migration of `tateCup_assoc_shiftDown_core`.
No added hypotheses beyond `h`. -/
theorem tateCup_assoc_shiftDown_core (A B C : Rep k G) (p q r : ℤ)
    (h : IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftDown A) B C p q r) :
    tateBracketComposite_lhs (k := k) (G := G) A B C p q r
      = tateBracketComposite_rhs (k := k) (G := G) A B C p q r := by
  rw [tateBracketComposite_lhs_unfold, tateBracketComposite_rhs_unfold]
  simp only [tateDegCast_eq_eqToHom]
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hOuterL :
      tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G)
          (𝟙 (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G)) (((p - 1) + q) + 1) r ≫
        (tateCohomologyFunctor ((((p - 1) + q) + 1) + r)).map
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      = tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
          (((p - 1) + q) + 1) r := by
    have hf := hcup.functorial (𝟙 (shiftDown (A ⊗ B : Rep k G))) (𝟙 C)
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (𝟙 (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G))
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (by simp) (((p - 1) + q) + 1) r
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at hf
    exact hf.symm
  have hFold2 :
      ((tateCohomologyFunctor (((p - 1) + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)))
          ⊗ₘ 𝟙 (tateCohomology C r)) ≫
        tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
          (((p - 1) + 1) + q) r
      = tateCup (shiftDown A ⊗ B : Rep k G) C ((shiftDown A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((shiftDown A ⊗ B) ⊗ C : Rep k G)) (((p - 1) + 1) + q) r ≫
          (tateCohomologyFunctor ((((p - 1) + 1) + q) + r)).map
            ((α_ (shiftDown A) B C).hom ≫
              shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
                shiftDownMap (α_ A B C).inv) := by
    have hf := hcup.functorial
      (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) (𝟙 C)
      ((α_ (shiftDown A) B C).hom ≫
        shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
          shiftDownMap (α_ A B C).inv)
      (𝟙 ((shiftDown A ⊗ B) ⊗ C : Rep k G))
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (by
        rw [MonoidalCategory.tensorHom_id, Category.id_comp]
        exact (shiftDown_assoc_left_square A B C).symm)
      (((p - 1) + 1) + q) r
    simpa using hf
  have hcomm : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂) {X Y : Rep k G} (f : X ⟶ Y),
      (tateCohomologyFunctor d₁).map f
          ≫ eqToHom (congrArg (tateCohomology Y) hd)
        = eqToHom (congrArg (tateCohomology X) hd)
          ≫ (tateCohomologyFunctor d₂).map f := by
    intro d₁ d₂ hd X Y f; subst hd; simp
  have hcupdeg : ∀ (d d' e : ℤ) (hd : d = d') {X Y Z : Rep k G} (φ : X ⊗ Y ⟶ Z),
      (eqToHom (congrArg (tateCohomology X) hd)
            ⊗ₘ 𝟙 (tateCohomology Y e)) ≫ tateCup X Y Z φ d' e
        = tateCup X Y Z φ d e
          ≫ eqToHom (congrArg (tateCohomology Z) (by rw [hd])) := by
    intro d d' e hd X Y Z φ; subst hd; simp
  rw [hOuterL,
    hcupdeg (((p - 1) + 1) + q) (((p - 1) + q) + 1) r (by ring)
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))]
  rw [reassoc_of% hFold2]
  have h' : IsTateCupAssoc (k := k) (G := G) (shiftDown A) B C ((p - 1) + 1) q r := by
    rw [show ((p - 1) + 1 : ℤ) = p from by ring]; exact h
  rw [isTateCupAssoc_iff] at h'
  rw [reassoc_of% h']
  congr 1
  congr 1
  congr 1
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (α_ (shiftDown A) B C).hom),
    ← Functor.map_comp_assoc, Iso.inv_hom_id,
    (tateCohomologyFunctor (p - 1 + 1 + (q + r))).map_id, Category.id_comp,
    ← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))),
    ← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (shiftDownMap (α_ A B C).inv)),
    eqToHom_trans]

/-! ## Slot-A LHS (left-bracketing) first-slot `shiftDown` transports (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr), LHS
-- left-bracketing transport.  Seam-form migration of the legacy no-override block
-- `tateCup_assoc_shiftDown_step_mpr_lhs` (TateAssocZero:275): the raw
-- `tateδ (shiftDownShortComplex_shortExact …) n ≫ eqToHom` occurrences are carried
-- over the seam symbols `tateShiftDownδ` / `tateDegCast`, and the proof replays the
-- legacy reduction over the seam-form transport `tateShiftDownδ_tateCup_left`
-- (in place of the legacy `tateδ_tateCup_shiftDown_left`), with the two `eqToHom`
-- cancellations replaced by `tateDegCast_trans`/`tateDegCast_refl`.  Elaborates under
-- default heartbeats (no override in the legacy either).
/-- **LHS (left-bracketing) first-slot `shiftDown` transport (seam form)** for the
backward slot-A associativity step. Faithful migration of
`tateCup_assoc_shiftDown_step_mpr_lhs`. No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mpr_lhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) (p - 1) q)
        (𝟙 (tateCohomology C r)) ≫
      tateCup (k := k) (G := G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) ((p - 1) + q) r ≫
        tateShiftDownδ ((A ⊗ B) ⊗ C) (((p - 1) + q) + r) ≫
        tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (show ((((p - 1) + q) + r) + 1 : ℤ) = (((p - 1) + q) + 1) + r by ring)
      = tensorHom
          (tensorHom (tateShiftDownδ A (p - 1))
            (𝟙 (tateCohomology B q))) (𝟙 (tateCohomology C r)) ≫
        tensorHom (tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown A ⊗ B)
            (𝟙 (CFT.Foundations.shiftDown A ⊗ B)) ((p - 1) + 1) q)
          (𝟙 (tateCohomology C r)) ≫
        tensorHom ((tateCohomologyFunctor (((p - 1) + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))))
          (𝟙 (tateCohomology C r)) ≫
        tensorHom (tateDegCast (CFT.Foundations.shiftDown (A ⊗ B : Rep k G))
            (show ((((p - 1) + 1) + q) : ℤ) = ((p - 1) + q) + 1 by ring))
          (𝟙 (tateCohomology C r)) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown (A ⊗ B)) C
            (CFT.Foundations.shiftDown (A ⊗ B) ⊗ C)
            (𝟙 (CFT.Foundations.shiftDown (A ⊗ B) ⊗ C)) (((p - 1) + q) + 1) r ≫
        (tateCohomologyFunctor ((((p - 1) + q) + 1) + r)).map
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
  have h_o := tateShiftDownδ_tateCup_left (A ⊗ B) C ((p - 1) + q) r
  have h_i := tateShiftDownδ_tateCup_left A B (p - 1) q
  rw [← h_o]
  conv_lhs =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  conv_rhs =>
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [Category.assoc]
    rw [h_i]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [Category.assoc, Category.assoc, tateDegCast_trans, tateDegCast_refl,
      Category.comp_id]

/-- **LHS (left-bracketing) first-slot `shiftDown` transport for the FORWARD step
(seam form).** Faithful migration of `tateCup_assoc_shiftDown_step_mp_lhs`; the
`.symm` of the backward orientation. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp), LHS
theorem tateCup_assoc_shiftDown_step_mp_lhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom
          (tensorHom (tateShiftDownδ A (p - 1))
            (𝟙 (tateCohomology B q))) (𝟙 (tateCohomology C r)) ≫
        tensorHom (tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown A ⊗ B)
            (𝟙 (CFT.Foundations.shiftDown A ⊗ B)) ((p - 1) + 1) q)
          (𝟙 (tateCohomology C r)) ≫
        tensorHom ((tateCohomologyFunctor (((p - 1) + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))))
          (𝟙 (tateCohomology C r)) ≫
        tensorHom (tateDegCast (CFT.Foundations.shiftDown (A ⊗ B : Rep k G))
            (show ((((p - 1) + 1) + q) : ℤ) = ((p - 1) + q) + 1 by ring))
          (𝟙 (tateCohomology C r)) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown (A ⊗ B)) C
            (CFT.Foundations.shiftDown (A ⊗ B) ⊗ C)
            (𝟙 (CFT.Foundations.shiftDown (A ⊗ B) ⊗ C)) (((p - 1) + q) + 1) r ≫
        (tateCohomologyFunctor ((((p - 1) + q) + 1) + r)).map
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      = tensorHom (tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) (p - 1) q)
          (𝟙 (tateCohomology C r)) ≫
        tateCup (k := k) (G := G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) ((p - 1) + q) r ≫
          tateShiftDownδ ((A ⊗ B) ⊗ C) (((p - 1) + q) + r) ≫
          tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
            (show ((((p - 1) + q) + r) + 1 : ℤ) = (((p - 1) + q) + 1) + r by ring) :=
  (tateCup_assoc_shiftDown_step_mpr_lhs A B C p q r).symm

/-! ## Slot-A backward associativity step (seam form) -/

-- The legacy 16M-heartbeat override (TateAssocZero:988) drops to ≤800k here via
-- ELABORATION.md technique 13: the leading first-slot connecting iso `E` and the
-- target connecting iso `M` are carried over the seam symbols
-- `tateShiftDownδ`/`tateDegCast`; `IsIso E`/`IsIso M` come from the generic seam
-- lemma `isIso_tateShiftDownδ` (never re-deriving the nested `((A⊗B)⊗C)` acyclicity
-- in place), and `set M` uses the INFERRED type (no explicit ascription) — the two
-- technique-13 fixes that bring the nested-tensor `whnf` cost under 800k.  Core
-- reconciliation via `tateCup_assoc_shiftDown_core`; RHS bridges via the
-- `_seam` helpers above.
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mpr).
/-- **Backward slot-A associativity step (seam form).** The `shiftDown A`
associativity identity in bidegree `(p, q, r)` implies the one in bidegree
`(p - 1, q, r)` for `A`.  Faithful migration of `tateCup_assoc_shiftDown_step_mpr`.
No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mpr (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftDown A) B C p q r →
      IsTateCupAssoc (k := k) (G := G) A B C (p - 1) q r := by
  intro _h
  have hδA : IsIso (tateShiftDownδ A (p - 1)) := isIso_tateShiftDownδ A (p - 1)
  have hEin : IsIso (MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
      (𝟙 (tateCohomology B q))) := by
    rw [show MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
          (𝟙 (tateCohomology B q))
        = (MonoidalCategory.tensorIso (asIso (tateShiftDownδ A (p - 1)))
            (Iso.refl (tateCohomology B q))).hom from by
      rw [MonoidalCategory.tensorIso_hom, asIso_hom, Iso.refl_hom]]
    infer_instance
  have hE : IsIso (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))) := by
    rw [MonoidalCategory.tensorHom_id]; infer_instance
  rw [isTateCupAssoc_iff]
  refine (cancel_epi (inv (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))))).1 ?_
  set E := (tateShiftDownδ A (p - 1) ⊗ₘ 𝟙 (tateCohomology B q))
      ⊗ₘ 𝟙 (tateCohomology C r) with hEdef
  have hδT : IsIso (tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r)) :=
    isIso_tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r)
  set M : tateCohomology ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r) ⟶
      tateCohomology (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
        ((p - 1 + q + 1) + r) :=
    tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r) ≫
      tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
        (show (p - 1 + q + r + 1 : ℤ) = (p - 1 + q + 1) + r by ring) with hMdef
  have hMiso : IsIso M := by
    -- ELABORATION.md 13b: rewrite `M` to its value FIRST so the goal (whose
    -- universes are pinned) drives factor-wise `IsIso`; the `tateDegCast` factor is
    -- exposed as `eqToHom` (iso), and `hpδT` supplies the `tateShiftDownδ` factor via
    -- the `IsIso.comp_isIso` instance — never re-deriving the nested acyclicity, and
    -- never restating `tateDegCast` standalone (which would leak universe metavars).
    rw [hMdef, tateDegCast_eq_eqToHom]
    infer_instance
  -- LHS transport: `LHS ≫ M = E ≫ tateBracketComposite_lhs` (via `_step_mpr_lhs_seam`).
  have hLM :
      ((tateCup A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) (p - 1) q ⊗ₘ
            𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p - 1 + q) r) ≫ M
        = E ≫ tateBracketComposite_lhs A B C p q r := by
    rw [hMdef, tateBracketComposite_lhs_unfold]
    exact (Category.assoc _ _ _).trans
      (tateCup_assoc_shiftDown_step_mpr_lhs A B C p q r)
  -- RHS transport + associator δ-bridge: `RHS ≫ M = E ≫ tateBracketComposite_rhs`.
  have hR :
      ((α_ (tateCohomology A (p - 1)) (tateCohomology B q)
              (tateCohomology C r)).hom ≫
          (𝟙 (tateCohomology A (p - 1)) ⊗ₘ
              tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
            tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) (p - 1) (q + r) ≫
              (tateCohomologyFunctor (p - 1 + (q + r))).map (α_ A B C).inv ≫
                eqToHom (by rw [show (p - 1 + (q + r) : ℤ) = p - 1 + q + r by ring])) ≫ M
        = E ≫ tateBracketComposite_rhs A B C p q r := by
    have MPR := tateCup_assoc_shiftDown_step_mpr_rhs A B C p q r
    have htail := tateCup_assoc_shiftDown_step_mpr_rhs_deltaBridge_tail A B C p q r
    rw [hEdef, hMdef, tateBracketComposite_rhs_unfold]
    simp only [Category.assoc]
    -- Convert the A-side associator degree cast from `eqToHom` to `tateDegCast`, fold
    -- the target-δ bridge tail (`htail`), then reassociate the RHS through `MPR`
    -- (both sides land in the fully right-associated form).
    rw [← tateDegCast_eq_eqToHom, htail, reassoc_of% MPR]
    ring
  -- Combine: cancel the target connecting iso `M` (a mono) after reconciling the two
  -- transported bracket composites via the `shiftDown A` associativity core `_h`.
  have key :
      ((tateCup A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) (p - 1) q ⊗ₘ
            𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p - 1 + q) r) ≫ M
        = ((α_ (tateCohomology A (p - 1)) (tateCohomology B q)
              (tateCohomology C r)).hom ≫
          (𝟙 (tateCohomology A (p - 1)) ⊗ₘ
              tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
            tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) (p - 1) (q + r) ≫
              (tateCohomologyFunctor (p - 1 + (q + r))).map (α_ A B C).inv ≫
                eqToHom (by rw [show (p - 1 + (q + r) : ℤ) = p - 1 + q + r by ring])) ≫ M := by
    rw [hLM, tateCup_assoc_shiftDown_core A B C p q r _h, ← hR]
  exact congrArg (fun z => inv E ≫ z) ((cancel_mono M).1 key)

-- PORT (port-cup-l14-1): the source's `set_option maxHeartbeats 600000 in` is dead in this
-- repository (MEASURED: `lake build CFT.Cup.TateAssocSlotA` green at the default budget), so it
-- was removed (TechDebt.md §20: a core `set_option … in` declares a seam; compile without it first).
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- RHS side-transport, seam form.  Migration of `tateCup_assoc_shiftDown_step_mp_rhs`
-- (legacy 1.6M).  Generic in the first-slot map `f`; no `tateShiftDownδ`/junction is
-- crossed here, so this is a direct port.  The residual cost is the nested-tensor
-- `shiftDown A ⊗ (B ⊗ C)` `whnf` in `reassoc_of% hpre`; the `800000` override carries
-- the ELABORATION.md justification (nested-tensor 6-factor `whnf`, technique 13 —
-- there is no `set`/`have` ascription to drop and no `IsIso` to seal here, the tail
-- match is intrinsic, so this is the minimal viable budget).
/-- **RHS side-transport helper for the slot-A shiftDown mp step (seam form).**
Given the first-slot map `f : Ĥ(A, p-1) ⟶ Ĥ(shiftDown A, p)`, the composite
`E ≫ RHS_def` equals the normal form obtained by commuting `f` past the associator
and collapsing the `𝟙 ⊗ cup` factor by interchange.  Generic in `f`; faithful
migration of `tateCup_assoc_shiftDown_step_mp_rhs`.  No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mp_rhs (A B C : Rep k G) (p q r : ℤ)
    (f : tateCohomology A (p - 1) ⟶
      tateCohomology (CFT.Foundations.shiftDown A) p) :
    MonoidalCategory.tensorHom
        (MonoidalCategory.tensorHom f (𝟙 (tateCohomology B q)))
        (𝟙 (tateCohomology C r)) ≫
      ((α_ (tateCohomology (CFT.Foundations.shiftDown A) p)
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (CFT.Foundations.shiftDown A) p))
            (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) (B ⊗ C)
            (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))
            (𝟙 (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (α_ (CFT.Foundations.shiftDown A) B C).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring]))
      =
      (α_ (tateCohomology A (p - 1))
          (tateCohomology B q) (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom f (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) (B ⊗ C)
            (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))
            (𝟙 (CFT.Foundations.shiftDown A ⊗ (B ⊗ C))) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map
          (α_ (CFT.Foundations.shiftDown A) B C).inv ≫
        eqToHom (by rw [show (p + (q + r) : ℤ) = (p + q) + r by ring]) := by
  have hpre :
      MonoidalCategory.tensorHom
          (MonoidalCategory.tensorHom f (𝟙 (tateCohomology B q)))
          (𝟙 (tateCohomology C r)) ≫
        (α_ (tateCohomology (CFT.Foundations.shiftDown A) p)
            (tateCohomology B q) (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (CFT.Foundations.shiftDown A) p))
            (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r)
      = (α_ (tateCohomology A (p - 1))
            (tateCohomology B q) (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom f
            (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) := by
    rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [reassoc_of% hpre]

/-! ## shiftUp right-slot seam helpers (migrated from `TateAssocZero`)

The two declarations below are the transport-API migration of
`tateδ_tateCup_shiftUp_right` and `isTateCupAssoc_shift_right_up_lhs` from
`CFT/Cup/TateAssocZero.lean`.  These are a *shiftUp* junction (raw `tateδ` on
`shiftUpShortComplex`), **not** the shiftDown seam that this module's
`tateShiftDownδ`/`tateDegCast` substrate owns, so they are ported verbatim over
the Foundations/`TransportApi` symbols with distinct `_seam` names.  Same
mathematical content as the legacy copies; no added hypotheses. -/

/-- **Second-slot canonical cup shiftUp `δ`-transport helper** (landed under
`cup-12-5-4-1`). The right-slot analogue of `tateδ_tateCup_shiftUp_left`: push the *second-slot*
Tate connecting map `tateδ` of the whole-group shift SES
`0 → B → Ind_G(B) → shiftUp B → 0` through the *canonical* second-slot cup
`tateCup A B (A ⊗ B) (𝟙 _)`, reconciling the shifted target `A ⊗ shiftUp B` vs
`shiftUp (A ⊗ B)` via `shiftUpPairingRight` and `IsTateCup.functorial`. The sign
`(-1)^{p.natAbs}` is the `delta_right` scalar.

Proof: instantiate `IsTateCup.delta_right` (via `tateCup_isTateCup`) with
`SB = shiftUpShortComplex B`, `SC = shiftUpShortComplex (A ⊗ B)`, first slot `A`,
middle pairing `indPairingRight A B (A ⊗ B) (𝟙 _)`, `φ' = 𝟙 (A ⊗ B)`,
`φ'' = shiftUpPairingRight A B (A ⊗ B) (𝟙 _)`, ladder squares discharged by
`shiftUp_ladder_right_f`/`shiftUp_ladder_right_g` (as in `isTateCup_agree_right_step`).
Then `IsTateCup.functorial` with `fC = shiftUpPairingRight A B (A ⊗ B) (𝟙 _)`
rewrites the shifted-target canonical cup as the canonical cup into
`A ⊗ shiftUp B` post-composed with `(tateCohomologyFunctor _).map fC`.

Generic in the first slot `A` and second module `B` (target `A ⊗ B`), so the
associativity assembly `isTateCupAssoc_shift_right_up` instantiates it both at the
OUTER cup (`A := A ⊗ B`, `B := C`) and the INNER cup (`A := B`, `B := C`).
No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right) + (i) (functorial). -/
theorem tateδ_tateCup_shiftUp_right (A B : Rep k G) (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCup (k := k) (G := G) A (CFT.Foundations.shiftUp B)
              (A ⊗ CFT.Foundations.shiftUp B) (𝟙 (A ⊗ CFT.Foundations.shiftUp B)) p q ≫
            (tateCohomologyFunctor (p + q)).map
              (shiftUpPairingRight A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))) ≫
            TateCohomology.δ
              (CFT.Foundations.shiftUpShortComplex_shortExact (A ⊗ B : Rep k G)) (p + q) ≫
            eqToHom (show tateCohomology (A ⊗ B : Rep k G) ((p + q) + 1)
                = tateCohomology (A ⊗ B : Rep k G) (p + (q + 1)) by
              rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]))
      = tensorHom (𝟙 (tateCohomology A p))
            (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact B) q) ≫
          tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p (q + 1) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hSB := CFT.Foundations.shiftUpShortComplex_shortExact B
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B : Rep k G))
  -- Second-slot `δ`-compatibility for the canonical pairing `𝟙 (A ⊗ B)`.
  have hd := hcup.delta_right A hSB hSC
    (indPairingRight A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ B : Rep k G)) (shiftUpPairingRight A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using
      shiftUp_ladder_right_f A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.id_tensorHom] using
      (shiftUp_ladder_right_g A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))).symm) p q
  -- Functoriality (clause (i)) folds the shifted-target cup into the canonical
  -- cup into `A ⊗ shiftUp B` post-composed with `map (shiftUpPairingRight …)`.
  have hfun := hcup.functorial (𝟙 A) (𝟙 (CFT.Foundations.shiftUp B))
    (shiftUpPairingRight A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ CFT.Foundations.shiftUp B : Rep k G))
    (shiftUpPairingRight A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id]) p q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun
  rw [← Category.assoc, ← hfun]
  exact hd
-- Nested `tateCup`/`shiftUp` tensor objects make ModuleCat `isDefEq` elaboration of the
-- statement expensive; this bump is a pure performance cost (no extra mathematics).
-- Nested `((A⊗B)⊗C)` ModuleCat `whnf` in the final `key`-`congrArg`/`.trans` step is
-- genuine cost (ELABORATION.md 13); measured 486108 heartbeats (`#count_heartbeats`),
-- so 800000 is the least `2^k·200000` budget that suffices. The `hstep` ascription
-- was dropped (technique 13(a)) to keep it under budget.
-- PORT (port-cup-l14-1): the source's `set_option maxHeartbeats 600000 in` is dead in this
-- repository (MEASURED: `lake build CFT.Cup.TateAssocSlotA` green at the default budget), so it
-- was removed (TechDebt.md §20: a core `set_option … in` declares a seam; compile without it first).
open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **LHS `E`-transport helper for the third-slot (`C`) up step**
(`cup-12-5-4-1-3`). Computes `E ≫ LHS`, where `LHS` is the left-hand side of
`IsTateCupAssoc A B C p q (r+1)` (`isTateCupAssoc_iff`) and
`E = 𝟙_{ĤᵖA ⊗ ĤᵍB} ⊗ tateδ (shiftUpShortComplex_shortExact C) r`, into the
slot-`C` `shiftUp` normal form consumed by the parent combine
`isTateCupAssoc_shift_right_up` (`cup-12-5-4-1-5`). The right-slot sibling of
`isTateCupAssoc_shift_mid_up_rhs` (`cup-12-5-3-1-3`).

Recipe (run-4 ledger): (1) a tensor-interchange `have hstep` (proved by
`tensorHom_comp_tensorHom` + `id_comp`/`comp_id`) rewrites `E ≫ (cupAB ⊗ 𝟙)`
into `(cupAB ⊗ 𝟙_{Ĥʳ shiftUpC}) ≫ (𝟙_{Ĥ^{p+q}(A⊗B)} ⊗ tateδ_C)`; (2)
`tateδ_tateCup_shiftUp_right (A⊗B) C (p+q) r` (sign `(-1)^{(p+q).natAbs}`)
rewrites `(𝟙 ⊗ tateδ_C) ≫ outerCup (p+q) (r+1)` into the scalar `shiftUp`-cup
form; (3) `Preadditive.comp_smul` collects the scalar. Here the SES's `X₁`/`X₃`
are *definitionally* `C`/`shiftUp C` (both from `cokernel (shiftUpHom C)`), so no
`.X₁`/`.X₃` junction stall arises. No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13): associativity, slot C dimension shift (up) -/
theorem isTateCupAssoc_shift_right_up_lhs (A B C : Rep k G) (p q r : ℤ) :
    tensorHom (𝟙 (tateCohomology A p ⊗ tateCohomology B q))
        (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C) r) ≫
      (tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
            (𝟙 (tateCohomology C (r + 1))) ≫
        tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) (r + 1)) =
      ((-1 : k) ^ (p + q).natAbs) •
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
              rw [show (((p + q) + r) + 1 : ℤ) = (p + q) + (r + 1) by ring])) := by
  -- Tensor interchange: slide the connecting map `tateδ_C` past the first-slot cup.
  -- Standalone `have` (per the sibling ledger), though here both endpoints are
  -- syntactically well-typed since `X₁ = C`, `X₃ = shiftUp C` definitionally.
  -- ELABORATION.md 13(a): do NOT ascribe the nested-tensor equation type on `hstep`
  -- (the ascription forces an `isDefEq`/`whnf` of the `Ĥ A p ⊗ Ĥ B q` ModuleCat tensor
  -- that times out at 800k). Derive `hstep` directly from `whisker_exchange` (which
  -- carries its own cheap inferred type from the pinned arguments) and normalize the
  -- whiskerings back to `tensorHom` form with a syntactic `simp only`.
  have hstep := MonoidalCategory.whisker_exchange
      (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
      (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact C) r)
  simp only [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id] at hstep
  -- `key : (𝟙 ⊗ tateδ_C) ≫ outerCup = (-1)^{(p+q)} • (shiftUp-cup body)`.
  have key := (tateδ_tateCup_shiftUp_right (A ⊗ B) C (p + q) r).symm
  -- Assemble in term mode (`.trans`/`congrArg`): every intermediate composite crosses
  -- the `(shiftUpShortComplex C).X₃` vs `shiftUp C` junction, which is defeq only at
  -- `default` (not `instances`) transparency, so `rw`'s motive type-check stalls; a
  -- term-mode chain is checked at `default` transparency and goes through.
  -- ELABORATION.md 13(a): extract each congrArg leg as an unascribed `have` so the
  -- nested `((A⊗B)⊗C)` ModuleCat tensor is never `whnf`'d by a `.trans` metavariable
  -- type-ascription check; each `have` carries its own already-elaborated (cheap) type.
  have h1 := congrArg (· ≫ tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) (r + 1))
    hstep
  have h2 := congrArg (tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
      (𝟙 (tateCohomology (CFT.Foundations.shiftUp C) r)) ≫ ·) key
  exact (Category.assoc _ _ _).symm.trans
    (h1.trans ((Category.assoc _ _ _).trans
      (h2.trans (CategoryTheory.Linear.comp_smul _ _ _ _ _ _))))

/-! ## Slot-A converse associativity core (seam form)

The converse `shiftDown`-side associativity core reconciliation, migrated from
the legacy `16M`-heartbeat block `tateCup_assoc_shiftDown_core_converse`
(TateAssocZero:1232) and its two private `Φ`-decomposition helpers `_hL`/`_hR`
(TateAssocZero:1099/:1173).  Every STATEMENT is carried over the transport-API
wrappers: the bracketing legs read `tateBracketComposite_lhs`/`_rhs` (the
migrated `core_lhs`/`_rhs`) and the folded connecting composites read the
`@[irreducible]` wrappers `tateConnComposite_converse_lhs`/`_rhs`
(`CFT/Cup/TransportApi.lean`, group (G′)), so the hL/hR seam signatures see a
single symbol on each side instead of the nested-tensor chain that timed the
legacy signatures out even at `800000` heartbeats (elab-api-m3-2 Session 7).
Each proof body unfolds the wrappers (`…_unfold`), re-exposes the legacy
`eqToHom` form (`tateDegCast_eq_eqToHom`), and then replays the legacy
functorial-fold / `eqToHom`-naturality chase unchanged. -/

-- The legacy 16M-heartbeat override (TateAssocZero:1099) drops to ≤800k here
-- because the STATEMENT is carried over the API wrappers `tateBracketComposite_lhs`
-- (LHS) and `tateConnComposite_converse_lhs` (RHS) — the nested-tensor object is
-- spelled once at each wrapper's own elaboration, not at this signature
-- (elab-api-m3-2-2; ELABORATION.md 1).  The residual proof cost is the two
-- functorial folds `hOuterL`/`hFold2`, a strict subset of the already-proven-800k
-- `tateCup_assoc_shiftDown_core` work.  MEASURED: exceeds 300000 heartbeats
-- (the nested-tensor `whnf` in the folds is intrinsic), fits under 800000.
-- PORT (port-cup-l14-1): the source's `set_option maxHeartbeats 600000 in` is dead in this
-- repository (MEASURED: `lake build CFT.Cup.TateAssocSlotA` green at the default budget), so it
-- was removed (TechDebt.md §20: a core `set_option … in` declares a seam; compile without it first).
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- converse core LHS `Φ`-decomposition.
/-- **Converse core LHS `Φ`-decomposition (seam form).** The transported
left-bracketing `shiftDown A` composite `tateBracketComposite_lhs` equals the
folded connecting composite `tateConnComposite_converse_lhs`.  Faithful migration
of the private `tateCup_assoc_shiftDown_core_converse_hL`; pure functorial /
`eqToHom` fold chain, no hypotheses. -/
private theorem tateCup_assoc_shiftDown_core_converse_hL (A B C : Rep k G) (p q r : ℤ) :
    tateBracketComposite_lhs (k := k) (G := G) A B C p q r
      = tateConnComposite_converse_lhs (k := k) (G := G) A B C p q r := by
  rw [tateBracketComposite_lhs_unfold, tateConnComposite_converse_lhs_unfold]
  simp only [tateDegCast_eq_eqToHom]
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hOuterL :
      tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G)
          (𝟙 (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G)) (((p - 1) + q) + 1) r ≫
        (tateCohomologyFunctor ((((p - 1) + q) + 1) + r)).map
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      = tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
          (((p - 1) + q) + 1) r := by
    have hf := hcup.functorial (𝟙 (shiftDown (A ⊗ B : Rep k G))) (𝟙 C)
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (𝟙 (shiftDown (A ⊗ B : Rep k G) ⊗ C : Rep k G))
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (by simp) (((p - 1) + q) + 1) r
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at hf
    exact hf.symm
  have hFold2 :
      ((tateCohomologyFunctor (((p - 1) + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)))
          ⊗ₘ 𝟙 (tateCohomology C r)) ≫
        tateCup (shiftDown (A ⊗ B : Rep k G)) C (shiftDown ((A ⊗ B) ⊗ C : Rep k G))
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
          (((p - 1) + 1) + q) r
      = tateCup (shiftDown A ⊗ B : Rep k G) C ((shiftDown A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((shiftDown A ⊗ B) ⊗ C : Rep k G)) (((p - 1) + 1) + q) r ≫
          (tateCohomologyFunctor ((((p - 1) + 1) + q) + r)).map
            ((α_ (shiftDown A) B C).hom ≫
              shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
                shiftDownMap (α_ A B C).inv) := by
    have hf := hcup.functorial
      (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) (𝟙 C)
      ((α_ (shiftDown A) B C).hom ≫
        shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
          shiftDownMap (α_ A B C).inv)
      (𝟙 ((shiftDown A ⊗ B) ⊗ C : Rep k G))
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (by
        rw [MonoidalCategory.tensorHom_id, Category.id_comp]
        exact (shiftDown_assoc_left_square A B C).symm)
      (((p - 1) + 1) + q) r
    simpa using hf
  have hcupdeg : ∀ (d d' e : ℤ) (hd : d = d') {X Y Z : Rep k G} (φ : X ⊗ Y ⟶ Z),
      (eqToHom (congrArg (tateCohomology X) hd)
            ⊗ₘ 𝟙 (tateCohomology Y e)) ≫ tateCup X Y Z φ d' e
        = tateCup X Y Z φ d e
          ≫ eqToHom (congrArg (tateCohomology Z) (by rw [hd])) := by
    intro d d' e hd X Y Z φ; subst hd; simp
  rw [hOuterL,
    hcupdeg (((p - 1) + 1) + q) (((p - 1) + q) + 1) r (by ring)
      (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))]
  rw [reassoc_of% hFold2]
  simp only [Category.assoc]

-- The legacy 16M-heartbeat override (TateAssocZero:1173) drops to ≤800k here
-- because the STATEMENT reads `tateBracketComposite_rhs` (LHS) and
-- `tateConnComposite_converse_rhs` (RHS) — the nested-tensor object is spelled
-- once at each wrapper's elaboration, not at this signature (elab-api-m3-2-2;
-- ELABORATION.md 1).  The residual proof cost is the `hcomm` `eqToHom`
-- naturality chase, a strict subset of `tateCup_assoc_shiftDown_core`.
-- MEASURED: exceeds 300000 heartbeats (nested-tensor `isDefEq`), fits under 800000.
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- converse core RHS `Φ`-decomposition.
/-- **Converse core RHS `Φ`-decomposition (seam form).** The transported
right-bracketing `shiftDown A` composite `tateBracketComposite_rhs` equals the
folded connecting composite `tateConnComposite_converse_rhs` (associator bridge
folded in).  Faithful migration of the private
`tateCup_assoc_shiftDown_core_converse_hR`; `eqToHom`-naturality chase, no
hypotheses. -/
private theorem tateCup_assoc_shiftDown_core_converse_hR (A B C : Rep k G) (p q r : ℤ) :
    tateBracketComposite_rhs (k := k) (G := G) A B C p q r
      = tateConnComposite_converse_rhs (k := k) (G := G) A B C p q r := by
  rw [tateBracketComposite_rhs_unfold, tateConnComposite_converse_rhs_unfold]
  simp only [tateDegCast_eq_eqToHom]
  have hcomm : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂) {X Y : Rep k G} (f : X ⟶ Y),
      (tateCohomologyFunctor d₁).map f
          ≫ eqToHom (congrArg (tateCohomology Y) hd)
        = eqToHom (congrArg (tateCohomology X) hd)
          ≫ (tateCohomologyFunctor d₂).map f := by
    intro d₁ d₂ hd X Y f; subst hd; simp
  symm
  simp only [Category.assoc]
  congr 1
  congr 1
  congr 1
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (α_ (shiftDown A) B C).hom),
    ← Functor.map_comp_assoc, Iso.inv_hom_id,
    (tateCohomologyFunctor (p - 1 + 1 + (q + r))).map_id, Category.id_comp,
    ← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))),
    ← reassoc_of% (hcomm (p - 1 + 1 + (q + r)) (p - 1 + 1 + q + r) (by ring)
        (shiftDownMap (α_ A B C).inv)),
    eqToHom_trans]

-- The legacy 16M-heartbeat override (TateAssocZero:1232) drops to ≤800k here: the
-- `Φ`-decomposition is assembled over the hL/hR seam lemmas and the wrappers, so
-- the nested-tensor objects never reach this signature.  Session 7 VERIFIED note:
-- reconcile the cancel_mono goal with `key` term-mode (`(hL).symm.trans (hcore.trans
-- hR)`) rather than `rw [← hL, ← hR]` — the `eqToHom`/`tateDegCast` motive does not
-- rw-match, but the term-mode `.trans` unifies up to defeq (`tateDegCast` is a thin
-- semireducible wrapper over `eqToHom`).  MEASURED: this assembly elaborates under
-- 300000 heartbeats (the `set Φ` fvar keeps `cancel_mono`/`Mono` search off the
-- nested tensor); 400000 is a safety margin (ELABORATION.md 1).
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- converse core reconciliation.
/-- **Converse `shiftDown`-side associativity core (seam form).** Equality of the
two fully-transported first-slot `shiftDown A` bracketing composites
(`tateBracketComposite_lhs`/`_rhs`) implies the `shiftDown A` associativity
identity `IsTateCupAssoc (shiftDown A) B C p q r`.  Faithful migration of
`tateCup_assoc_shiftDown_core_converse`; the single genuinely-new obligation of
the forward step, whose bracketing legs pass the non-iso `shiftDownPairingLeft`
folds.  No added hypotheses beyond `hcore`. -/
theorem tateCup_assoc_shiftDown_core_converse (A B C : Rep k G) (p q r : ℤ)
    (hcore : tateBracketComposite_lhs (k := k) (G := G) A B C p q r
      = tateBracketComposite_rhs (k := k) (G := G) A B C p q r) :
    IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftDown A) B C p q r := by
  have hpL1 : IsIso (shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) :=
    isIso_shiftDownPairingLeft_id A (B ⊗ C)
  have hsm : IsIso (shiftDownMap (α_ A B C).inv) :=
    inferInstanceAs (IsIso (CFT.Foundations.shiftDownMapIso (α_ A B C)).inv)
  have hinner : IsIso ((α_ (shiftDown A) B C).hom ≫
      shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
        shiftDownMap (α_ A B C).inv) := by infer_instance
  -- Name the connecting composite `Φ` once so the `Mono Φ` instance below is a
  -- direct local hypothesis (avoids typeclass search re-`whnf`ing the nested tensor
  -- via the `mono_comp` path, which times out at the default `synthInstance` budget).
  set Φ := (tateCohomologyFunctor ((((p - 1) + 1) + q) + r)).map
        ((α_ (shiftDown A) B C).hom ≫
          shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            shiftDownMap (α_ A B C).inv) ≫
      tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C))
        (show ((((p - 1) + 1) + q) + r : ℤ) = (((p - 1) + q) + 1) + r by ring) with hΦdef
  have hΦ : IsIso Φ := by rw [hΦdef, tateDegCast_eq_eqToHom]; infer_instance
  -- `Φ` is now an atomic fvar, so this resolves via the `IsIso → Mono` instance
  -- and `hΦ` without touching the nested-tensor object.
  have hmonoΦ : Mono Φ := inferInstance
  suffices h' : IsTateCupAssoc (k := k) (G := G) (shiftDown A) B C ((p - 1) + 1) q r by
    rwa [show ((p - 1) + 1 : ℤ) = p from by ring] at h'
  rw [isTateCupAssoc_iff]
  refine (cancel_mono Φ).1 ?_
  -- Session 7 VERIFIED: term-mode `.trans` (not `rw [← hL, ← hR]`) — the goal's
  -- folded composite matches the (irreducible) wrappers only up to defeq.
  have key := (tateCup_assoc_shiftDown_core_converse_hL A B C p q r).symm.trans
    (hcore.trans (tateCup_assoc_shiftDown_core_converse_hR A B C p q r))
  rw [tateConnComposite_converse_lhs_unfold, tateConnComposite_converse_rhs_unfold] at key
  rw [hΦdef]
  exact key

-- The legacy 16M-heartbeat override (TateAssocZero:1277) drops to ≤800k here: the
-- E/M/hLM/hR transport block is a direct mirror of the landed `step_mpr_seam`
-- (TateAssocSlotA:480), carried over the seam symbols `tateShiftDownδ`/`tateDegCast`
-- (ELABORATION.md technique 13) and the `tateBracketComposite_lhs/_rhs` API wrappers.
-- `IsIso E` comes from the generic seam lemma `isIso_tateShiftDownδ` (never re-deriving
-- the first-slot acyclicity), and `set M` carries the explicit universe-pinned type
-- ascription.  Unlike the backward step, the tail cancels the epi `E` (not the mono `M`)
-- and hands the resulting core equality to `tateCup_assoc_shiftDown_core_converse`.
-- MEASURED under 800000.
open CFT.Foundations CategoryTheory.MonoidalCategory in
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp).
/-- **Forward slot-A associativity step (seam form).** The associativity identity in
bidegree `(p - 1, q, r)` for `A` implies the one in bidegree `(p, q, r)` for
`shiftDown A`.  Faithful migration of `tateCup_assoc_shiftDown_step_mp`: reuse the
backward step's transports (`_step_mpr_lhs_seam`/`_step_mpr_rhs_seam`) to express the two
`A`-cup bracketings post-composed by the connecting map `M` as the iso `E` applied to
`tateBracketComposite_lhs/_rhs`; the hypothesis says the two `A`-cup bracketings agree,
so cancelling the epi `E` gives the core equality, and
`tateCup_assoc_shiftDown_core_converse` turns that into the `shiftDown A`
associativity.  No added hypotheses. -/
theorem tateCup_assoc_shiftDown_step_mp (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k := k) (G := G) A B C (p - 1) q r →
      IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftDown A) B C p q r := by
  intro h
  have hδA : IsIso (tateShiftDownδ A (p - 1)) := isIso_tateShiftDownδ A (p - 1)
  have hEin : IsIso (MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
      (𝟙 (tateCohomology B q))) := by
    rw [show MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
          (𝟙 (tateCohomology B q))
        = (MonoidalCategory.tensorIso (asIso (tateShiftDownδ A (p - 1)))
            (Iso.refl (tateCohomology B q))).hom from by
      rw [MonoidalCategory.tensorIso_hom, asIso_hom, Iso.refl_hom]]
    infer_instance
  have hE : IsIso (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (tateShiftDownδ A (p - 1))
        (𝟙 (tateCohomology B q)))
      (𝟙 (tateCohomology C r))) := by
    rw [MonoidalCategory.tensorHom_id]; infer_instance
  set E := (tateShiftDownδ A (p - 1) ⊗ₘ 𝟙 (tateCohomology B q))
      ⊗ₘ 𝟙 (tateCohomology C r) with hEdef
  set M : tateCohomology ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r) ⟶
      tateCohomology (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
        ((p - 1 + q + 1) + r) :=
    tateShiftDownδ ((A ⊗ B) ⊗ C : Rep k G) (p - 1 + q + r) ≫
      tateDegCast (CFT.Foundations.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
        (show (p - 1 + q + r + 1 : ℤ) = (p - 1 + q + 1) + r by ring) with hMdef
  -- LHS transport: `LHS ≫ M = E ≫ tateBracketComposite_lhs` (via `_step_mpr_lhs_seam`).
  have hLM :
      ((tateCup A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) (p - 1) q ⊗ₘ
            𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ B : Rep k G) C ((A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p - 1 + q) r) ≫ M
        = E ≫ tateBracketComposite_lhs A B C p q r := by
    rw [hMdef, tateBracketComposite_lhs_unfold]
    exact (Category.assoc _ _ _).trans
      (tateCup_assoc_shiftDown_step_mpr_lhs A B C p q r)
  -- RHS transport + associator δ-bridge: `RHS ≫ M = E ≫ tateBracketComposite_rhs`.
  have hR :
      ((α_ (tateCohomology A (p - 1)) (tateCohomology B q)
              (tateCohomology C r)).hom ≫
          (𝟙 (tateCohomology A (p - 1)) ⊗ₘ
              tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
            tateCup A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) (p - 1) (q + r) ≫
              (tateCohomologyFunctor (p - 1 + (q + r))).map (α_ A B C).inv ≫
                eqToHom (by rw [show (p - 1 + (q + r) : ℤ) = p - 1 + q + r by ring])) ≫ M
        = E ≫ tateBracketComposite_rhs A B C p q r := by
    have MPR := tateCup_assoc_shiftDown_step_mpr_rhs A B C p q r
    have htail := tateCup_assoc_shiftDown_step_mpr_rhs_deltaBridge_tail A B C p q r
    rw [hEdef, hMdef, tateBracketComposite_rhs_unfold]
    simp only [Category.assoc]
    rw [← tateDegCast_eq_eqToHom, htail, reassoc_of% MPR]
    ring
  -- Core-of-base: the hypothesis says the two `A`-cup bracketings agree; post-composing
  -- by `M` and rewriting via `hLM`/`hR` turns this into `E ≫ lhs = E ≫ rhs`; cancel the
  -- epi `E` to get the transported bracket-composite equality.
  have hh := (isTateCupAssoc_iff A B C (p - 1) q r).mp h
  have hcore : tateBracketComposite_lhs (k := k) (G := G) A B C p q r
      = tateBracketComposite_rhs (k := k) (G := G) A B C p q r := by
    have hEcore : E ≫ tateBracketComposite_lhs A B C p q r
        = E ≫ tateBracketComposite_rhs A B C p q r := by
      rw [← hLM, ← hR]; exact congrArg (fun z => z ≫ M) hh
    exact (cancel_epi E).1 hEcore
  -- Converse core turns the core equality into `shiftDown A@p` associativity.
  exact tateCup_assoc_shiftDown_core_converse A B C p q r hcore

/-! ## Public slot-A API: junction-free lemmas migrated verbatim from `TateAssocZero`

The declarations below carry the FULL legacy statements (raw `tateδ` / `eqToHom`
form) of the slot-A public API items that have no `.X₁`/`.X₃` junction obstruction
(base case, the shiftUp/shiftDown `δ`-transports, the shift-down `δ`-naturality
bridge, the second-slot `delta_right` transport, and the assembled step iff).
They are byte-identical to the legacy `CFT/Cup/TateAssocZero.lean` declarations
(no added hypotheses, no weakened conclusions); the junction-hard slot-A API is
provided above under its public names over the transport-API seam symbols. -/

/-- **Associativity of the Tate cup product in bidegree `(0,0,0)`**
(`cup:tate` associativity, base case `cup:assoc-comm`). The two bracketings of the
degree-`(0,0,0)` cup on the canonical identity pairings agree after transport
along the tensor associator (`α_` in `ModuleCat k` on the source, and via
`tateCohomologyFunctor` of `α_` in `Rep k G` on the target). Both bracketings are
computed, via `IsTateCup.degree_zero`, from `invariantsCup` on the invariants, and
the residual identity is the degree-`0` associativity `invariantsCup_assoc_zero`;
the triple tensor `tateH0ToTateZero A ⊗ tateH0ToTateZero B ⊗ tateH0ToTateZero C`
is epi (each factor is epi by `tateTyingExactRight`, tensor of surjections is
surjective) and cancels on the left, as in `isTateCup_agree_zero_zero`. The
second-slot `α_`-transport `tateCup ⋯ 𝟙 ≫ (tateCohomologyFunctor _).map (α_).inv`
is first folded into a single cup with pairing `(α_ A B C).inv` by
`IsTateCup.functorial`. No added hypotheses. -/
-- blueprint.tex cup:assoc-comm (Prop. 2.13, associativity, degree-0 case)
theorem tateCup_assoc_zero_zero_zero (A B C : Rep k G) :
    MonoidalCategory.tensorHom
        (tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) 0 0)
        (𝟙 (tateCohomology C 0)) ≫
        tateCup (k := k) (G := G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (0 + 0) 0 =
      (α_ (tateCohomology A 0) (tateCohomology B 0)
          (tateCohomology C 0)).hom ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A 0))
          (tateCup (k := k) (G := G) B C (B ⊗ C) (𝟙 (B ⊗ C)) 0 0) ≫
        tateCup (k := k) (G := G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) 0 (0 + 0) ≫
        (tateCohomologyFunctor (0 + (0 + 0))).map (α_ A B C).inv ≫
        eqToHom (by rw [show (0 + (0 + 0) : ℤ) = (0 + 0) + 0 by ring]) := by
  -- Lighter, purely categorical assembly (no `tateCup` applied to elements):
  -- cancel the triple epi `(eA ⊗ eB) ⊗ eC` on the left, then reduce both
  -- bracketings via the *morphism* form of `IsTateCup.degree_zero` and the
  -- interchange/associator-naturality laws to `invariantsCup` bracketings, which
  -- agree by `invariantsCup_assoc_zero`.
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hepiA : Epi (CFT.Foundations.tateH0ToTateZero A) :=
    (CFT.Foundations.tateTyingExactRight A).2
  have hepiB : Epi (CFT.Foundations.tateH0ToTateZero B) :=
    (CFT.Foundations.tateTyingExactRight B).2
  have hepiC : Epi (CFT.Foundations.tateH0ToTateZero C) :=
    (CFT.Foundations.tateTyingExactRight C).2
  have epiAB : Epi (MonoidalCategory.tensorHom
      (CFT.Foundations.tateH0ToTateZero A) (CFT.Foundations.tateH0ToTateZero B)) := by
    rw [ModuleCat.epi_iff_surjective]
    simpa only [ModuleCat.hom_tensorHom] using
      TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).1 hepiA)
        ((ModuleCat.epi_iff_surjective _).1 hepiB)
  have epi3 : Epi (MonoidalCategory.tensorHom
      (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
        (CFT.Foundations.tateH0ToTateZero B)) (CFT.Foundations.tateH0ToTateZero C)) := by
    rw [ModuleCat.epi_iff_surjective]
    simpa only [ModuleCat.hom_tensorHom] using
      TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).1 epiAB)
        ((ModuleCat.epi_iff_surjective _).1 hepiC)
  -- degree-`(0,0)` reductions of the four cups involved (morphism form)
  have hAB := hcup.degree_zero A B (A ⊗ B) (𝟙 (A ⊗ B))
  have hBC := hcup.degree_zero B C (B ⊗ C) (𝟙 (B ⊗ C))
  have hABC := hcup.degree_zero (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C))
  have hAcup := hcup.degree_zero A (B ⊗ C) ((A ⊗ B) ⊗ C) (α_ A B C).inv
  -- fold the second-slot associator transport into a single cup with pairing `(α_).inv`
  have hfold :
      tateCup (k := k) (G := G) A (B ⊗ C) ((A ⊗ B) ⊗ C) (α_ A B C).inv 0 0
        = tateCup (k := k) (G := G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) 0 0 ≫
            (tateCohomologyFunctor (0 + 0)).map (α_ A B C).inv := by
    have h := hcup.functorial (𝟙 A) (𝟙 (B ⊗ C)) (α_ A B C).inv
        (𝟙 (A ⊗ (B ⊗ C))) (α_ A B C).inv
        (by rw [MonoidalCategory.id_tensorHom_id]) 0 0
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
    exact h
  -- the goal's degree is normalised to `0` below (`Int.reduceAdd`); normalise `hfold` alike so it
  -- rewrites with `rw` (the source used `erw` across `0 + 0` vs `0`)
  simp only [Int.reduceAdd] at hfold
  rw [← cancel_epi (MonoidalCategory.tensorHom
    (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
      (CFT.Foundations.tateH0ToTateZero B)) (CFT.Foundations.tateH0ToTateZero C))]
  simp only [Int.reduceAdd, eqToHom_refl, Category.comp_id]
  -- LHS: `((eA ⊗ eB) ⊗ eC) ≫ (cupAB ⊗ 𝟙) ≫ cupABC`  ↦  `(icAB ⊗ 𝟙) ≫ icABC ≫ e`
  slice_lhs 1 2 => rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hAB,
    ← Category.id_comp (CFT.Foundations.tateH0ToTateZero C),
    ← MonoidalCategory.tensorHom_comp_tensorHom]
  slice_lhs 2 3 => rw [hABC]
  -- RHS: interchange + associator naturality + fold ↦ `αH0 ≫ (𝟙 ⊗ icBC) ≫ icABC' ≫ e`
  slice_rhs 1 2 => rw [MonoidalCategory.associator_naturality]
  slice_rhs 2 3 => rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hBC,
    ← Category.id_comp (CFT.Foundations.tateH0ToTateZero A),
    ← MonoidalCategory.tensorHom_comp_tensorHom]
  slice_rhs 4 5 => rw [← hfold]
  slice_rhs 3 4 => rw [hAcup]
  rw [← Category.assoc, invariantsCup_assoc_zero]
  simp only [Category.assoc]

/-- **First-slot canonical cup shiftUp `δ`-transport helper** (`cup-12-5-2-1-1`).
Push the first-slot Tate connecting map `tateδ` of the whole-group shift SES
`0 → A → Ind_G(A) → shiftUp A → 0` through the *canonical* first-slot cup
`tateCup A B (A ⊗ B) (𝟙 _)`, reconciling the shifted target `shiftUp A ⊗ B` vs
`shiftUp (A ⊗ B)` via `shiftUpPairingLeft` and `IsTateCup.functorial`.

Proof: instantiate `IsTateCup.delta_left` (via `tateCup_isTateCup`) with
`SA = shiftUpShortComplex A`, `SC = shiftUpShortComplex (A ⊗ B)`, second slot `B`,
middle pairing `indPairingLeft A B (A ⊗ B) (𝟙 _)`, `φ' = 𝟙 (A ⊗ B)`,
`φ'' = shiftUpPairingLeft A B (A ⊗ B) (𝟙 _)`, the two ladder squares discharged by
`shiftUp_ladder_left_f`/`shiftUp_ladder_left_g` (as in `isTateCup_step_left`).
Then `IsTateCup.functorial` with `fC = shiftUpPairingLeft A B (A ⊗ B) (𝟙 _)`
rewrites the shifted-target canonical cup as the canonical cup into
`shiftUp A ⊗ B` post-composed with `(tateCohomologyFunctor _).map fC`.

The generic form is parameterised by the first slot `A` and the second module `B`
(target `A ⊗ B`), so the OUTER cup target `(A ⊗ B) ⊗ C` is the instance
`A := A ⊗ B`, `B := C`. No added hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left) + (i) (functorial). -/
theorem tateδ_tateCup_shiftUp_left (A B : Rep k G) (p q : ℤ) :
    tensorHom (TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact A) p)
        (𝟙 (tateCohomology B q)) ≫
        tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) (p + 1) q
      = tateCup (k := k) (G := G) (CFT.Foundations.shiftUp A) B
            (CFT.Foundations.shiftUp A ⊗ B) (𝟙 (CFT.Foundations.shiftUp A ⊗ B)) p q ≫
          (tateCohomologyFunctor (p + q)).map
            (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) ≫
          TateCohomology.δ (CFT.Foundations.shiftUpShortComplex_shortExact (A ⊗ B)) (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hSA := CFT.Foundations.shiftUpShortComplex_shortExact A
  have hSC := CFT.Foundations.shiftUpShortComplex_shortExact ((A ⊗ B : Rep k G))
  -- First-slot `δ`-compatibility for the canonical pairing `𝟙 (A ⊗ B)`.
  have hd := hcup.delta_left hSA hSC B
    (indPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ B : Rep k G)) (shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.tensorHom_id] using
      shiftUp_ladder_left_f A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by simpa [CFT.Foundations.shiftUpShortComplex, CFT.Foundations.shiftUp,
        MonoidalCategory.tensorHom_id] using
      (shiftUp_ladder_left_g A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))).symm) p q
  -- Functoriality (clause (i)) folds the shifted-target cup into the canonical
  -- cup into `shiftUp A ⊗ B` post-composed with `map (shiftUpPairingLeft …)`.
  have hfun := hcup.functorial (𝟙 (CFT.Foundations.shiftUp A)) (𝟙 B)
    (shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (CFT.Foundations.shiftUp A ⊗ B : Rep k G))
    (shiftUpPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id]) p q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun
  rw [← Category.assoc, ← hfun]
  exact hd

/-- **First-slot canonical cup shiftDown `δ`-transport helper** (`cup-12-5-2-2-4`).
The `shiftDown` mirror of `tateδ_tateCup_shiftUp_left`: push the first-slot Tate
connecting map `tateδ` of the whole-group shift SES
`0 → shiftDown A → Ind_G(A) → A → 0` (`shiftDownShortComplex A`, so `X₁ = shiftDown A`,
`X₃ = A`) through the *canonical* first-slot cup `tateCup A B (A ⊗ B) (𝟙 _)`,
reconciling the shifted source `shiftDown A ⊗ B` vs `shiftDown (A ⊗ B)` via
`shiftDownPairingLeft` and `IsTateCup.functorial`.

Proof: instantiate `IsTateCup.delta_left` (via `tateCup_isTateCup`) with
`SA = shiftDownShortComplex A`, `SC = shiftDownShortComplex (A ⊗ B)`, second slot
`B`, middle pairing `indPairingLeft A B (A ⊗ B) (𝟙 _)`,
`φ' = shiftDownPairingLeft A B (A ⊗ B) (𝟙 _)` (the shifted `X₁`-term pairing),
`φ'' = 𝟙 (A ⊗ B)` (the `X₃`-term pairing), the two ladder squares discharged by
`shiftDown_ladder_left_f`/`shiftDown_ladder_left_g` (note the `.symm` orientation on
the `_f` square, as in the forward branch of `isTateCup_step_left`). Then
`IsTateCup.functorial` with `fC = shiftDownPairingLeft A B (A ⊗ B) (𝟙 _)` folds the
shifted-target canonical cup into `shiftDown (A ⊗ B)` as the canonical cup into
`shiftDown A ⊗ B` post-composed with `map (shiftDownPairingLeft …)`.

Since for the `shiftDown` SES the shifted term is `X₁`, the shifted cup sits on the
LEFT of the `delta_left` equation; hence `map (shiftDownPairingLeft …)` appears
after the canonical shifted cup on the LEFT-hand side (this is the mirror of the
`shiftUp` helper, where the shifted term is `X₃` and the map lands on the right).
No added hypotheses. This helper is shared with the forward half `cup-12-5-2-2-1`.

blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left) + (i) (functorial). -/
theorem tateδ_tateCup_shiftDown_left (A B : Rep k G) (p q : ℤ) :
    tensorHom (TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact A) p)
        (𝟙 (tateCohomology B q)) ≫
        tateCup (k := k) (G := G) (CFT.Foundations.shiftDown A) B
            (CFT.Foundations.shiftDown A ⊗ B) (𝟙 (CFT.Foundations.shiftDown A ⊗ B)) (p + 1) q ≫
          (tateCohomologyFunctor ((p + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)))
      = tateCup (k := k) (G := G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p q ≫
          TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact (A ⊗ B)) (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  have hSA := CFT.Foundations.shiftDownShortComplex_shortExact A
  have hSC := CFT.Foundations.shiftDownShortComplex_shortExact ((A ⊗ B : Rep k G))
  -- First-slot `δ`-compatibility for the canonical pairing `𝟙 (A ⊗ B)` on the
  -- `shiftDown` SES (`X₁ = shiftDown A`, `X₃ = A`).
  have hd := hcup.delta_left hSA hSC B
    (indPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (shiftDownPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ B : Rep k G))
    (by simpa [CFT.Foundations.shiftDownShortComplex, CFT.Foundations.shiftDown,
        MonoidalCategory.tensorHom_id] using
      (shiftDown_ladder_left_f A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))).symm)
    (by simpa [CFT.Foundations.shiftDownShortComplex, CFT.Foundations.shiftDown,
        MonoidalCategory.tensorHom_id] using
      shiftDown_ladder_left_g A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G))) p q
  -- Functoriality (clause (i)) folds the shifted-target cup into the canonical
  -- cup into `shiftDown A ⊗ B` post-composed with `map (shiftDownPairingLeft …)`.
  have hfun := hcup.functorial (𝟙 (CFT.Foundations.shiftDown A)) (𝟙 B)
    (shiftDownPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (CFT.Foundations.shiftDown A ⊗ B : Rep k G))
    (shiftDownPairingLeft A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id]) (p + 1) q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun
  refine Eq.trans ?_ hd
  congr 1
  exact hfun.symm

/-- **Tate `δ`-naturality across the shift-down SESes** (whnf-safe form).
The Tate connecting map `tateδ` is natural across the two shift-down short exact
sequences `0 → shiftDown A → Ind_G A → A → 0` and
`0 → shiftDown B → Ind_G B → B → 0` related by a `G`-module map `f : A ⟶ B`.
This is the shift-DOWN mirror of `Foundations.tateδ_shiftUpShortComplex_naturality`,
specialising `Foundations.tateδ_naturality` to `F := shiftDownShortComplexMap f`
(whose `τ₁ = shiftDownMap f` and `τ₃ = f`).  Phrased through the
`ShortComplex`-morphism projections `(shiftDownShortComplexMap f).τ₁` / `.τ₃`
so that BOTH `tateδ` occurrences and BOTH `tateCohomologyFunctor.map`
occurrences land on the *same syntactic* `shiftDownShortComplex _` component
objects; callers recover the `shiftDownMap f` / `f` form via the `@[simp]`
projection lemmas `shiftDownShortComplexMap_τ₁` / `_τ₃`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12): `δ` is natural.
theorem tateδ_shiftDownShortComplex_naturality {A B : Rep k G} (f : A ⟶ B) (n : ℤ) :
    TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact A) n
        ≫ (tateCohomologyFunctor (n + 1)).map (shiftDownShortComplexMap f).τ₁
      = (tateCohomologyFunctor n).map (shiftDownShortComplexMap f).τ₃
          ≫ TateCohomology.δ (CFT.Foundations.shiftDownShortComplex_shortExact B) n :=
  TateCohomology.δ_naturality (CFT.Foundations.shiftDownShortComplex_shortExact A)
    (CFT.Foundations.shiftDownShortComplex_shortExact B) (shiftDownShortComplexMap f) n

open CFT.Foundations CategoryTheory.MonoidalCategory in
/-- **Reusable second-slot `shiftDown` transport for `tateCup`** (`cup-12-5-4-2`
support). The shift-DOWN dual of `tateCup_shiftUp_delta_right`: instantiates
`IsTateCup.delta_right` (`tateCup_isTateCup`) at the second-slot shift-down short
exact sequence `0 → shiftDown B → Ind_G B → B → 0`
(`shiftDownShortComplex_shortExact B`, so `X₁ = shiftDown B`, `X₂ = Ind_G B`,
`X₃ = B`), for an arbitrary pairing `φ : A ⊗ B ⟶ C`. On `X₃ = B` the pairing is
`φ` itself, on the middle `X₂ = Ind_G B` it is `indPairingRight A B C φ`, and on
`X₁ = shiftDown B` it is `shiftDownPairingRight A B C φ`; the two ladder squares
are `shiftDown_ladder_right_f` (injection square, `hφ'`) and
`shiftDown_ladder_right_g` (norm square, `hφ''`). Packaged so the associativity
assembly `isTateCupAssoc_shift_right_down` (`cup-12-5-4-2`) can reuse it for both
the inner `B ⌣ C` cup (with `A := B`, target `B ⊗ C`, `φ := 𝟙`) and the outer
`(A ⊗ B) ⌣ C` cup (with `A := A ⊗ B`, target `(A ⊗ B) ⊗ C`, `φ := 𝟙`). No added
hypotheses.

blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right); foundations:dim-shift -/
theorem tateCup_shiftDown_delta_right (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCup A B C φ p q ≫
          TateCohomology.δ (shiftDownShortComplex_shortExact C) (p + q) ≫
          eqToHom (by
            change tateCohomology (shiftDown C) ((p + q) + 1)
              = tateCohomology (shiftDown C) (p + (q + 1))
            rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (TateCohomology.δ (shiftDownShortComplex_shortExact B) q) ≫
        tateCup A (shiftDown B) (shiftDown C)
          (shiftDownPairingRight A B C φ) p (q + 1) := by
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A
    (shiftDownShortComplex_shortExact B) (shiftDownShortComplex_shortExact C)
    (indPairingRight A B C φ) (shiftDownPairingRight A B C φ) φ
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.id_tensorHom] using
      (shiftDown_ladder_right_f A B C φ).symm)
    (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.id_tensorHom] using
      shiftDown_ladder_right_g A B C φ) p q
  exact hFd
theorem tateCup_assoc_shiftDown_step (A B C : Rep k G) (p q r : ℤ) :
    IsTateCupAssoc (k := k) (G := G) A B C (p - 1) q r ↔
      IsTateCupAssoc (k := k) (G := G) (CFT.Foundations.shiftDown A) B C p q r :=
  ⟨tateCup_assoc_shiftDown_step_mp A B C p q r,
    tateCup_assoc_shiftDown_step_mpr A B C p q r⟩
end CFT.Cup
