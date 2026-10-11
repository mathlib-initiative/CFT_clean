/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocSlotA

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftUpB

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateDualShiftBridge


/-!
# Slot-B `shiftDown` step machinery on the transport API (`CFT/Cup/TateAssocSlotB.lean`)

This module is the transport-API migration of the slot-B (middle-slot `B`)
`shiftDown` step machinery formerly carried in `CFT/Cup/TateAssocShiftDown.lean`
(which the migration retires; see `tasks/sources/TRANSPORT-API.md` migration map
and `tasks/sources/ELABORATION.md` technique 1).  It imports `groupCohomology.TateAssocSlotA`
(which owns, after the slot-A migration, both the shift-down seam substrate —
`tateShiftDownδ_naturality`, `tateDegCast_map`, `tateDegCast_tateShiftDownδ`,
`tateShiftDownδ_tateCup_left` — and the slot-A public API `IsTateCupAssoc` /
`isTateCupAssoc_iff`), plus the shift/pairing substrate reached through
`groupCohomology.TateAssocShiftUpB` and `groupCohomology.TateDualShiftBridge` (exactly the imports
of the legacy `TateAssocShiftDown`).  It does **not** import `TateAssocShiftDown`
or `TateAssocZero`.

The `.X₁`/`.X₃` short-complex projection junction — the semireducible defeq that
forced the `attribute [local reducible] shiftDown shiftDownShortComplex` hacks and
the `1M`/`4M`-heartbeat overrides in the legacy module — is owned **once**, in the
slot-A seam `δ`-naturality lemma `tateShiftDownδ_naturality`.  Every downstream
bridge identity that crosses that junction is re-proved over the sealed
`@[irreducible]` seam symbols `tateShiftDownδ` / `tateDegCast`, so no downstream
statement or proof ever `whnf`s the junction and the reducibility hack is removed.

Declarations carry the `_seam` suffix to coexist with the still-present legacy
copies in `TateAssocShiftDown.lean` during the migration; the public-API assembly
(`elab-api-m4-2`) wires them into the public names and orphans `TateAssocShiftDown`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as `CFT/Cup/TateAssocSlotA.lean` does.
noncomputable local instance fintypeOfFiniteTateAssocSlotB : Fintype G := Fintype.ofFinite G

/-! ## Associator `δ`-naturality bridge (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (down), δ-naturality
-- Seam-form migration of the legacy `tateδ_map_associator_bridge_down`
-- (`CFT/Cup/TateAssocShiftDown.lean:427`): the inline `eqToHom(congrArg
-- (tateCohomology _))` casts are gone and the whole identity IS the slot-A seam
-- lemma `tateShiftDownδ_naturality` at `(α_ A B C).inv`, which owns the `.X₁`/`.X₃`
-- junction once (the legacy proof re-crossed it via
-- `tateδ_shiftDownShortComplex_naturality` + `.τ₁`/`.τ₃` projections).  Elaborates
-- under default heartbeats.
/-- **Associator `δ`-naturality bridge for the middle-slot downward assembly
(seam form)** (`cup-12-5-3-2-4-2`). The Tate connecting map (as `tateShiftDownδ`)
commutes with the associator `(α_ A B C).inv` across the two shift-down SESes of
`(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)`.  Faithful migration of
`tateδ_map_associator_bridge_down`; identical mathematical content over the seam
symbol.  No added hypotheses. -/
theorem tateδ_map_associator_bridge_down_seam (A B C : Rep k G) (n : ℤ) :
    (tateCohomologyFunctor n).map (α_ A B C).inv ≫
        tateShiftDownδ ((A ⊗ B) ⊗ C) n
      = tateShiftDownδ (A ⊗ (B ⊗ C)) n ≫
        (tateCohomologyFunctor (n + 1)).map (shiftDownMap (α_ A B C).inv) :=
  tateShiftDownδ_naturality (α_ A B C).inv n

/-! ## Functorial combine-core bridges (seam form, default heartbeats) -/

-- Cost note: the legacy copies carried a `1.6M`-heartbeat override, but that cost
-- was an artefact of the section-wide `attribute [local reducible] shiftDown
-- shiftDownShortComplex` hack forcing `whnf` through the `.X₁`/`.X₃` junction on
-- every nested `tateCup`.  With the hack removed and the clean `TransportApi`
-- import context, this pure-`functorial` bridge (no `tateδ`, no junction crossing)
-- elaborates under the DEFAULT budget (MEASURED: compiles at 200000).
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **LHS functorial bridge for the middle-slot downward combine core**
(`cup-12-5-3-2-4-1-1-1`). Shift-DOWN dual of `tateCup_shift_mid_up_core_lhs`,
simpler in that NO `tateδ` appears (the down connecting maps sit on the unshifted
side, handled by the assembly). Rewrites the fully `shiftDown`-transported left
bracketing of `isTateCupAssoc_shift_mid_down_core` as the canonical `𝟙`-pairing
left bracketing of `ih A (shiftDown B) C` (base bidegree `(p, q + 1, r)`, see
`isTateCupAssoc_iff`) postcomposed by the common outer-target transport
`map ((shiftDownPairingRight A B (A⊗B) 𝟙 ▷ C) ≫ shiftDownPairingLeft (A⊗B) C _ 𝟙)`.

Both `shiftDownPairing` cups bridge to their canonical `𝟙`-pairing cups via
`(tateCup_isTateCup).functorial` with the trivial squares
`(𝟙 ⊗ 𝟙) ≫ φ' = 𝟙 ≫ φ'` (inner, `fC = shiftDownPairingRight A B (A⊗B) 𝟙`) and
`(fA ⊗ 𝟙) ≫ φ' = 𝟙 ≫ (fA ▷ C ≫ φ')` (outer,
`fA = shiftDownPairingRight A B (A⊗B) 𝟙`), so the residual functor-`map` factors
collect into the single outer transport. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (down), LHS bridge
theorem isTateCupAssoc_shift_mid_down_core_lhs_seam (p q r : ℤ) (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (tateCup A (TateCohomology.shiftDown B) (TateCohomology.shiftDown (A ⊗ B))
          (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) p (q + 1))
        (𝟙 (tateCohomology C r)) ≫
      tateCup (TateCohomology.shiftDown (A ⊗ B)) C (TateCohomology.shiftDown ((A ⊗ B) ⊗ C))
          (shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (p + (q + 1)) r)
      = (MonoidalCategory.tensorHom
            (tateCup A (TateCohomology.shiftDown B) (A ⊗ TateCohomology.shiftDown B)
              (𝟙 (A ⊗ TateCohomology.shiftDown B)) p (q + 1))
            (𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ TateCohomology.shiftDown B) C ((A ⊗ TateCohomology.shiftDown B) ⊗ C)
              (𝟙 ((A ⊗ TateCohomology.shiftDown B) ⊗ C)) (p + (q + 1)) r) ≫
        (tateCohomologyFunctor ((p + (q + 1)) + r)).map
            (MonoidalCategory.whiskerRight
                (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) C ≫
              shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
                (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  -- Inner cup functorial bridge: `shiftDownPairingRight` cup = `𝟙`-cup ≫ map(pairing).
  have hfun1 := hcup.functorial (𝟙 A) (𝟙 (TateCohomology.shiftDown B))
    (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 (A ⊗ TateCohomology.shiftDown B))
    (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id]) p (q + 1)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun1
  -- Outer cup functorial bridge along `fA = shiftDownPairingRight A B (A⊗B) 𝟙`.
  have hfun2 := hcup.functorial
    (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G)))
    (𝟙 C)
    (MonoidalCategory.whiskerRight
        (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) C ≫
      shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
        (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
    (𝟙 ((A ⊗ TateCohomology.shiftDown B) ⊗ C))
    (shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
      (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
    (by rw [MonoidalCategory.tensorHom_id, Category.id_comp]) (p + (q + 1)) r
  rw [CategoryTheory.Functor.map_id] at hfun2
  -- Unlike the up-core LHS bridge there is no trailing `tateδ`, so `hfun2` is
  -- rewritten directly (no `reassoc_of%`, whose `≫ ?h` pattern needs a tail).
  rw [hfun1, MonoidalCategory.comp_tensor_id, Category.assoc, hfun2]
  simp only [Category.assoc]

-- Cost note: as for the LHS bridge, the legacy `1.6M` override was a reducibility-
-- hack artefact; removed here, this pure-`functorial` bridge elaborates under the
-- DEFAULT budget (MEASURED: compiles at 200000).
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **RHS functorial bridge for the middle-slot downward combine core**
(`cup-12-5-3-2-4-1-1-2`). Shift-DOWN dual/mirror of the LHS bridge
`isTateCupAssoc_shift_mid_down_core_lhs` for the RIGHT bracketing; the analogue of
the up-core RHS bridge (`cup-12-5-3-1-4-2`). No `tateδ` appears (the down
connecting maps sit on the unshifted side, handled by the assembly). Rewrites the
fully `shiftDown`-transported right bracketing of
`isTateCupAssoc_shift_mid_down_core` (its RHS, minus the `map (shiftDownMapIso …)`
tail) as the canonical `𝟙`-pairing right bracketing of `ih A (shiftDown B) C`
(base bidegree `(p, q + 1, r)`, see `isTateCupAssoc_iff`) postcomposed by the
common outer-target transport
`map ((𝟙_A ◁ shiftDownPairingLeft B C (B⊗C) 𝟙) ≫ shiftDownPairingRight A (B⊗C) _ 𝟙)`.

Both `shiftDownPairing` cups bridge to their canonical `𝟙`-pairing cups via
`(tateCup_isTateCup).functorial`: the inner bridge along `fC = shiftDownPairingLeft
B C (B⊗C) 𝟙` (whiskered on the left by `𝟙_A`, so split with `id_tensor_comp`
rather than the LHS bridge's `comp_tensor_id`), the outer bridge along
`fB = shiftDownPairingLeft B C (B⊗C) 𝟙` with
`fC = (𝟙_A ◁ shiftDownPairingLeft …) ≫ shiftDownPairingRight A (B⊗C) _ 𝟙`.
The leading associator `α.hom` is untouched on both sides. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B shift (down), RHS bridge
theorem isTateCupAssoc_shift_mid_down_core_rhs_seam (p q r : ℤ) (A B C : Rep k G) :
    ((α_ (tateCohomology A p)
          (tateCohomology (shiftDown B) (q + 1))
          (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup (shiftDown B) C (shiftDown (B ⊗ C))
            (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) (q + 1) r) ≫
        tateCup A (shiftDown (B ⊗ C)) (shiftDown (A ⊗ (B ⊗ C)))
          (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
            (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p ((q + 1) + r))
      = ((α_ (tateCohomology A p)
            (tateCohomology (shiftDown B) (q + 1))
            (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup (shiftDown B) C ((TateCohomology.shiftDown B ⊗ C : Rep k G))
              (𝟙 ((TateCohomology.shiftDown B ⊗ C : Rep k G))) (q + 1) r) ≫
          tateCup A ((TateCohomology.shiftDown B ⊗ C : Rep k G))
              ((A ⊗ (TateCohomology.shiftDown B ⊗ C) : Rep k G))
              (𝟙 ((A ⊗ (TateCohomology.shiftDown B ⊗ C) : Rep k G))) p ((q + 1) + r)) ≫
        (tateCohomologyFunctor (p + ((q + 1) + r))).map
            (MonoidalCategory.whiskerLeft A
                (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) ≫
              shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
                (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) := by
  have hcup := tateCup_isTateCup (k := k) (G := G)
  -- Inner cup functorial bridge: `shiftDownPairingLeft` cup = `𝟙`-cup ≫ map(pairing).
  have hfun1 := hcup.functorial (𝟙 (TateCohomology.shiftDown B)) (𝟙 C)
    (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G)))
    (𝟙 ((TateCohomology.shiftDown B ⊗ C : Rep k G)))
    (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom_id]) (q + 1) r
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun1
  -- Outer cup functorial bridge along `fB = shiftDownPairingLeft B C (B⊗C) 𝟙`.
  have hfun2 := hcup.functorial (𝟙 A)
    (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G)))
    (MonoidalCategory.whiskerLeft A
        (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) ≫
      shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (𝟙 ((A ⊗ (TateCohomology.shiftDown B ⊗ C) : Rep k G)))
    (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
      (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
    (by rw [MonoidalCategory.id_tensorHom, Category.id_comp]) p ((q + 1) + r)
  rw [CategoryTheory.Functor.map_id] at hfun2
  -- Inner cup is whiskered on the LEFT (by `𝟙_A`), so split with `id_tensor_comp`
  -- (dual to the LHS bridge's `comp_tensor_id`).
  rw [hfun1, MonoidalCategory.id_tensor_comp, Category.assoc, hfun2]
  simp only [Category.assoc]

/-! ## Generic seam-form `shiftDown` `δ`-cup transports (left/right) -/

-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left) + foundations:dim-shift.
-- Generic seam-form migration of the legacy `tateCup_shiftDown_delta_left`
-- (`CFT/Cup/TateAssocShiftUpA.lean:235`): the statement is carried over the seam
-- symbols `tateShiftDownδ` / `tateDegCast` (clean `shiftDown C` codomain), so the
-- `.X₁`/`.X₃` junction is owned once here and every downstream instantiation (at
-- nested tensors) is pure substitution.  Proved at a GENERIC `A B C φ` (cheap: no
-- nested-tensor `whnf`) by unfolding the seam symbols to the raw form and applying
-- the legacy lemma (ELABORATION.md technique 1).
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Seam-form `shiftDown` left `δ`-cup transport** for an arbitrary pairing
`φ : A ⊗ B ⟶ C`.  Faithful seam migration of `tateCup_shiftDown_delta_left`;
identical mathematical content over the seam symbols.  No added hypotheses. -/
theorem tateShiftDownδ_tateCup_delta_left (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom (tateShiftDownδ A p)
          (𝟙 (tateCohomology B q)) ≫
        tateCup (TateCohomology.shiftDown A) B (TateCohomology.shiftDown C)
          (shiftDownPairingLeft A B C φ) (p + 1) q
      = tateCup A B C φ p q ≫
        tateShiftDownδ C (p + q) ≫
        tateDegCast (TateCohomology.shiftDown C)
          (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring) := by
  simp only [tateShiftDownδ_eq, tateDegCast_eq_eqToHom]
  exact tateCup_shiftDown_delta_left A B C φ p q

-- blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right, signed) + foundations:dim-shift.
-- Generic seam-form migration of the legacy `tateCup_shiftDown_delta_right`
-- (`CFT/Cup/TateAssocSlotA.lean:1308`); the `(-1)^p` sign is carried unchanged.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Seam-form `shiftDown` right `δ`-cup transport (signed)** for an arbitrary
pairing `φ : A ⊗ B ⟶ C`.  Faithful seam migration of
`tateCup_shiftDown_delta_right`; identical mathematical content over the seam
symbols.  No added hypotheses. -/
theorem tateShiftDownδ_tateCup_delta_right (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCup A B C φ p q ≫
          tateShiftDownδ C (p + q) ≫
          tateDegCast (TateCohomology.shiftDown C)
            (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring))
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateShiftDownδ B q) ≫
        tateCup A (TateCohomology.shiftDown B) (TateCohomology.shiftDown C)
          (shiftDownPairingRight A B C φ) p (q + 1) := by
  simp only [tateShiftDownδ_eq, tateDegCast_eq_eqToHom]
  exact tateCup_shiftDown_delta_right A B C φ p q

/-! ## `E`-transport step helpers (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (down), LHS.
-- Seam-form migration of the legacy `isTateCupAssoc_shift_mid_down_lhs`
-- (`CFT/Cup/TateAssocShiftDown.lean:47`, 1M override).  The raw `tateδ` + `eqToHom`
-- of the legacy statement are replaced by the seam symbols `tateShiftDownδ` /
-- `tateDegCast`, and the proof routes through the generic seam δ-cup transports
-- `tateShiftDownδ_tateCup_delta_right`/`_left` (own the `.X₁`/`.X₃` junction once) plus
-- the cup/cast commutation `tateCup_degCast_left`, so the `attribute [local
-- reducible] shiftDown shiftDownShortComplex` hack is REMOVED.  Elaborates under
-- default heartbeats.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **LHS-bracketing `E`-transport helper for the middle-slot downward step
(seam form)** (`cup-12-5-3-2-2`).  Faithful migration of
`isTateCupAssoc_shift_mid_down_lhs`; identical mathematical content over the seam
symbols (`tateShiftDownδ` for the outer/inner connecting maps, `tateDegCast` for
the degree slide).  No added hypotheses. -/
theorem isTateCupAssoc_shift_mid_down_lhs_seam (p q r : ℤ) (A B C : Rep k G) :
    ((-1 : k) ^ p.natAbs) •
        (MonoidalCategory.tensorHom (tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) p q)
              (𝟙 (tateCohomology C r)) ≫
          tateCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r ≫
          tateShiftDownδ (((A ⊗ B) ⊗ C : Rep k G)) ((p + q) + r) ≫
          tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
            (show (((p + q) + r) + 1 : ℤ) = (p + (q + 1)) + r by ring))
      = MonoidalCategory.tensorHom
            (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (tateShiftDownδ B q))
            (𝟙 (tateCohomology C r)) ≫
        (MonoidalCategory.tensorHom
            (tateCup A (shiftDown B) (shiftDown (A ⊗ B))
              (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) p (q + 1))
            (𝟙 (tateCohomology C r)) ≫
          tateCup (shiftDown (A ⊗ B)) C (shiftDown ((A ⊗ B) ⊗ C))
              (shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
                (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
              (p + (q + 1)) r) := by
  symm
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    ← tateShiftDownδ_tateCup_delta_right A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G)) p q,
    smul_tensorHom_id_local, Linear.smul_comp]
  -- Distribute the `⊗ₘ 𝟙_C` over the three-fold composition (in `⊗ₘ` form, NOT
  -- `▷`, to avoid the nested-tensor `whnf` — ELABORATION.md technique 13), then
  -- slide the `tateDegCast` past the outer cup via the generic `tateCup_degCast_left`
  -- and fold the outer `δ`-cup via the generic seam `delta_left`.
  rw [MonoidalCategory.comp_tensor_id, MonoidalCategory.comp_tensor_id,
    Category.assoc, Category.assoc,
    tateCup_degCast_left (TateCohomology.shiftDown (A ⊗ B)) C
      (TateCohomology.shiftDown ((A ⊗ B) ⊗ C))
      (shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
        (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (show (p + q) + 1 = p + (q + 1) by ring) r,
    ← Category.assoc (MonoidalCategory.tensorHom
      (tateShiftDownδ ((A ⊗ B : Rep k G)) (p + q))
      (𝟙 (tateCohomology C r))),
    tateShiftDownδ_tateCup_delta_left ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
      (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) (p + q) r]
  simp only [Category.assoc, tateDegCast_trans]

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (down), RHS.
-- Seam-form migration of the legacy `isTateCupAssoc_shift_mid_down_rhs`
-- (`CFT/Cup/TateAssocShiftDown.lean:116`, 4M override); the `(-1)^p` signed mirror
-- of the LHS helper.  Same seam recipe (associator naturality + the generic seam
-- δ-cup transports + `tateCup_degCast_right`); reducibility hack removed.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **RHS-bracketing `E`-transport helper for the middle-slot downward step
(seam form)** (`cup-12-5-3-2-3`).  Faithful migration of
`isTateCupAssoc_shift_mid_down_rhs`; identical mathematical content over the seam
symbols.  No added hypotheses. -/
theorem isTateCupAssoc_shift_mid_down_rhs_seam (p q r : ℤ) (A B C : Rep k G) :
    ((-1 : k) ^ p.natAbs) •
        ((α_ (tateCohomology A p) (tateCohomology B q)
              (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
          tateCup A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r) ≫
          tateShiftDownδ ((A ⊗ (B ⊗ C) : Rep k G)) (p + (q + r)) ≫
          tateDegCast (TateCohomology.shiftDown ((A ⊗ (B ⊗ C) : Rep k G)))
            (show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring))
      = MonoidalCategory.tensorHom
            (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (tateShiftDownδ B q))
            (𝟙 (tateCohomology C r)) ≫
        ((α_ (tateCohomology A p)
              (tateCohomology (shiftDown B) (q + 1))
              (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup (shiftDown B) C (shiftDown (B ⊗ C))
              (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) (q + 1) r) ≫
          tateCup A (shiftDown (B ⊗ C)) (shiftDown (A ⊗ (B ⊗ C)))
            (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
            p ((q + 1) + r)) := by
  symm
  rw [← Category.assoc, MonoidalCategory.associator_naturality, Category.assoc]
  try simp only [Category.assoc]
  rw [← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        (tateShiftDownδ B q ⊗ₘ 𝟙 (tateCohomology C r)))
      (𝟙 (tateCohomology A p) ⊗ₘ
        tateCup (shiftDown B) C (shiftDown (B ⊗ C))
          (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) (q + 1) r),
    tensorHom_comp_tensorHom, Category.id_comp,
    tateShiftDownδ_tateCup_delta_left B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G)) q r]
  -- Distribute the leading `𝟙_A ⊗ₘ (…)` in `⊗ₘ` form (NOT `◁`, avoiding the
  -- nested-tensor `whnf` — ELABORATION.md technique 13); slide the `tateDegCast` on
  -- `shiftDown (B⊗C)` past the outer cup's SECOND slot via `tateCup_degCast_right`,
  -- then fold the outer signed `δ`-cup via the generic seam `delta_right`.
  rw [MonoidalCategory.id_tensor_comp, MonoidalCategory.id_tensor_comp,
    Category.assoc, Category.assoc,
    tateCup_degCast_right A (TateCohomology.shiftDown (B ⊗ C))
      (TateCohomology.shiftDown (A ⊗ (B ⊗ C)))
      (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
        (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p (show (q + r) + 1 = (q + 1) + r by ring),
    ← Category.assoc (𝟙 (tateCohomology A p) ⊗ₘ
        tateShiftDownδ ((B ⊗ C : Rep k G)) (q + r))
      (tateCup A (shiftDown (B ⊗ C)) (shiftDown (A ⊗ (B ⊗ C)))
        (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p ((q + r) + 1)),
    ← tateShiftDownδ_tateCup_delta_right A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
      (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) p (q + r)]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, tateDegCast_trans]

/-! ## Combine core (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (down), core.
-- Seam-form migration of the legacy `isTateCupAssoc_shift_mid_down_core`
-- (`CFT/Cup/TateAssocShiftDown.lean:347`, 1.6M override).  The trailing `eqToHom`
-- of the legacy statement is carried as `tateDegCast`; the proof exposes the
-- `eqToHom` form (`tateDegCast_eq_eqToHom`) and replays the legacy reconciliation
-- over the `_seam` bridges (`isTateCupAssoc_shift_mid_down_core_lhs_seam`/`_rhs_seam`)
-- and the slot-A `isTateCupAssoc_iff`, so no reducibility hack is needed.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Middle-slot downward combine core (seam form)** (`cup-12-5-3-2-4-1`).
Combines the two `_seam` functorial bridges with the inductive associativity
input `ih A (shiftDown B) C` and the Rep-level ladder `shiftDown_assoc_mid_square`.
Faithful migration of `isTateCupAssoc_shift_mid_down_core`; identical mathematical
content over the seam symbols.  No added hypotheses beyond `ih`. -/
theorem isTateCupAssoc_shift_mid_down_core_seam (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p (q + 1) r)
    (A B C : Rep k G) :
    (MonoidalCategory.tensorHom
        (tateCup A (TateCohomology.shiftDown B) (TateCohomology.shiftDown (A ⊗ B))
          (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) p (q + 1))
        (𝟙 (tateCohomology C r)) ≫
      tateCup (TateCohomology.shiftDown (A ⊗ B)) C (TateCohomology.shiftDown ((A ⊗ B) ⊗ C))
          (shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
            (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) (p + (q + 1)) r)
      = ((α_ (tateCohomology A p)
              (tateCohomology (shiftDown B) (q + 1))
              (tateCohomology C r)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (tateCup (shiftDown B) C (shiftDown (B ⊗ C))
              (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G)))
              (q + 1) r) ≫
          tateCup A (shiftDown (B ⊗ C)) (shiftDown (A ⊗ (B ⊗ C)))
            (shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) p ((q + 1) + r) ≫
          (tateCohomologyFunctor (p + ((q + 1) + r))).map
              (shiftDownMapIso (α_ A B C)).inv ≫
          tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
            (show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring)) := by
  rw [tateDegCast_eq_eqToHom]
  have hrep :
      (α_ A (TateCohomology.shiftDown B) C).inv ≫
          (MonoidalCategory.whiskerRight
              (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) C ≫
            shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
              (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
        = (MonoidalCategory.whiskerLeft A
              (shiftDownPairingLeft B C ((B ⊗ C : Rep k G)) (𝟙 (B ⊗ C : Rep k G))) ≫
            shiftDownPairingRight A ((B ⊗ C : Rep k G)) ((A ⊗ (B ⊗ C) : Rep k G))
              (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
          (shiftDownMapIso (α_ A B C)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Category.assoc]
    exact (shiftDown_assoc_mid_square A B C).symm
  rw [isTateCupAssoc_shift_mid_down_core_lhs_seam p q r A B C,
    (isTateCupAssoc_iff A (TateCohomology.shiftDown B) C p (q + 1) r).mp
      (ih A (TateCohomology.shiftDown B) C),
    reassoc_of% (isTateCupAssoc_shift_mid_down_core_rhs_seam p q r A B C)]
  try simp only [Category.assoc]
  rw [← tateCohomologyFunctor_map_eqToHom
      (MonoidalCategory.whiskerRight
          (shiftDownPairingRight A B ((A ⊗ B : Rep k G)) (𝟙 (A ⊗ B : Rep k G))) C ≫
        shiftDownPairingLeft ((A ⊗ B : Rep k G)) C (((A ⊗ B) ⊗ C : Rep k G))
          (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))
      (show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring)]
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [hrep]
  simp only [Category.assoc]

/-! ## Associator/`δ` bridge with the degree casts (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dim shift (down), δ-naturality
-- PORT (PORT_STANDARD.md rule 6): extracted from the `hbr` step of
-- `isTateCupAssoc_shift_mid_down` (stated there at `q - 1`), to bring that proof under
-- 40 lines; generic in `q`, the assembly instantiates it at `q - 1`.
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Associator/`δ` bridge with degree casts** (slot `B`, downward).  The Tate
connecting map (as `tateShiftDownδ`) commutes with the associator `(α_ A B C).inv`,
with the degree reassociations written as `tateDegCast`s (SlotA `deltaBridge` recipe
over the seam substrate). -/
theorem tateδ_associator_degCast_bridge_mid_down_seam (p q r : ℤ) (A B C : Rep k G) :
    (tateCohomologyFunctor (p + (q + r))).map (α_ A B C).inv ≫
        tateDegCast (((A ⊗ B) ⊗ C : Rep k G))
          (show (p + (q + r) : ℤ) = (p + q) + r by ring) ≫
        tateShiftDownδ ((A ⊗ B) ⊗ C) ((p + q) + r) ≫
        tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
          (show (((p + q) + r) + 1 : ℤ) = (p + (q + 1)) + r by ring)
      = tateShiftDownδ (A ⊗ (B ⊗ C)) (p + (q + r)) ≫
        tateDegCast (TateCohomology.shiftDown (A ⊗ (B ⊗ C) : Rep k G))
          (show ((p + (q + r)) + 1 : ℤ) = p + ((q + 1) + r) by ring) ≫
        (tateCohomologyFunctor (p + ((q + 1) + r))).map
          (shiftDownMap (α_ A B C).inv) ≫
        tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
          (show (p + ((q + 1) + r) : ℤ) = (p + (q + 1)) + r by ring) := by
  conv_lhs => rw [tateDegCast_map_assoc, tateShiftDownδ_naturality_assoc,
    tateDegCast_tateShiftDownδ_assoc, ← tateDegCast_map_assoc, tateDegCast_trans]
  conv_rhs => rw [← tateDegCast_map_assoc, tateDegCast_trans]

/-! ## `shiftDownMapIso` versus `shiftDownMap` -/

-- PORT (PORT_STANDARD.md rule 2): the source proved this inline as `have hsd : … := rfl`
-- inside `isTateCupAssoc_shift_mid_down`, which made that proof unfold the two `CFT`
-- definitions `shiftDownMapIso` / `shiftDownMap` at default transparency.  Stated once here
-- as the definitional API lemma consumers use instead.
-- blueprint.tex foundations:dim-shift
/-- The inverse of the iso-induced shift-down map `shiftDownMapIso f` is the
morphism-induced shift-down map `shiftDownMap` of `f.inv` (both are `kernel.map` of
the same square). -/
theorem shiftDownMapIso_inv_eq_shiftDownMap {A B : Rep k G} (f : A ≅ B) :
    (TateCohomology.shiftDownMapIso f).inv = shiftDownMap f.inv := rfl

/-! ## Middle-slot (`B`) dimension-shift step, downward (seam form) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot B dimension shift (down).
-- Seam-form migration of the legacy `isTateCupAssoc_shift_mid_down`
-- (`CFT/Cup/TateAssocShiftDown.lean:459`, 4M override + the SECOND
-- `attribute [local reducible] shiftDown shiftDownShortComplex` hack at L443/444).
-- Assembled over the seam symbols (`tateShiftDownδ`, `tateDegCast`) from the `_seam`
-- helpers: the `.X₁`/`.X₃` junction is owned once by the seam substrate, the
-- IsIso facts come from the generic seam iso `isIso_tateShiftDownδ` (never re-deriving
-- the nested acyclicity), and the associator/δ reconciliation is the SlotA
-- `deltaBridge` recipe (`tateDegCast_map_assoc`, `tateShiftDownδ_naturality_assoc`,
-- `tateDegCast_tateShiftDownδ_assoc`).  The reducibility hack is REMOVED and the
-- 4M override is GONE: assembled over the seam substrate this elaborates under the
-- DEFAULT budget (MEASURED: compiles at 200000).
open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Middle-slot (`B`) dimension-shift step, downward** (`cup:tate`
associativity, slot `B`).  If associativity holds for all modules in bidegree
`(p, q, r)`, it holds in bidegree `(p, q - 1, r)`.  Faithful migration of the
legacy `isTateCupAssoc_shift_mid_down` (`TateAssocShiftDown.lean:459`, 4M override +
reducibility hacks); identical mathematical content, now assembled over the seam
symbols (`tateShiftDownδ`, `tateDegCast`) at the default budget with the
reducibility hack removed.  No added hypotheses beyond `ih`. -/
theorem isTateCupAssoc_shift_mid_down (p q r : ℤ)
    (ih : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r)
    (A B C : Rep k G) : IsTateCupAssoc (k := k) (G := G) A B C p (q - 1) r := by
  have hδT : IsIso (tateShiftDownδ (((A ⊗ B) ⊗ C : Rep k G)) ((p + (q - 1)) + r)) :=
    isIso_tateShiftDownδ _ _
  -- ELABORATION.md 13b: state `IsIso` of the whole composite `M` (its type is
  -- universe-pinned by `tateShiftDownδ` on the concrete object); NEVER state
  -- `IsIso (tateDegCast …)` standalone (which leaks universe metavars).
  have hMiso : IsIso (tateShiftDownδ (((A ⊗ B) ⊗ C : Rep k G)) ((p + (q - 1)) + r) ≫
      tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
        (show (((p + (q - 1)) + r) + 1 : ℤ) = (p + ((q - 1) + 1)) + r by ring)) := by
    rw [tateDegCast_eq_eqToHom]; infer_instance
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have ih' : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p ((q - 1) + 1) r := by
    intro A B C; rw [show (q - 1) + 1 = q by ring]; exact ih A B C
  have hlhs := isTateCupAssoc_shift_mid_down_lhs_seam (k := k) (G := G) p (q - 1) r A B C
  have hrhs := isTateCupAssoc_shift_mid_down_rhs_seam (k := k) (G := G) p (q - 1) r A B C
  have hcore := isTateCupAssoc_shift_mid_down_core_seam (k := k) (G := G) p (q - 1) r ih' A B C
  have hlhs' := congrArg (fun z => ((-1 : k) ^ p.natAbs) • z) hlhs
  have hrhs' := congrArg (fun z => ((-1 : k) ^ p.natAbs) • z) hrhs
  rw [smul_smul, hss, one_smul] at hlhs'
  rw [smul_smul, hss, one_smul] at hrhs'
  -- The associator/δ bridge (SlotA `deltaBridge` recipe over the seam substrate).
  have hbr := tateδ_associator_degCast_bridge_mid_down_seam p (q - 1) r A B C
  rw [isTateCupAssoc_iff]
  refine (cancel_mono (tateShiftDownδ (((A ⊗ B) ⊗ C : Rep k G)) ((p + (q - 1)) + r) ≫
      tateDegCast (TateCohomology.shiftDown (((A ⊗ B) ⊗ C : Rep k G)))
        (show (((p + (q - 1)) + r) + 1 : ℤ) = (p + ((q - 1) + 1)) + r by ring))).1 ?_
  rw [Category.assoc, hlhs', hcore]
  -- RHS: fold `map (α).inv ≫ (cast) ≫ tateShiftDownδ ≫ cast` via the bridge, then hrhs'.
  simp only [Category.assoc]
  rw [← tateDegCast_eq_eqToHom _
    (show (p + ((q - 1) + r) : ℤ) = (p + (q - 1)) + r by ring), hbr]
  rw [← shiftDownMapIso_inv_eq_shiftDownMap]
  rw [reassoc_of% hrhs']
  -- Residual: `c • (X ≫ Y) = (c • X) ≫ Y` (scalar/associativity bookkeeping only).
  simp only [Category.assoc, Linear.smul_comp]

/-! ## Assembly of associativity (`cup:tate`, `cup-12-5-5`) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity (final assembly).
-- Public-API assembly migrated here from the legacy `TateAssocShiftDown.lean:560`
-- (elab-api-m4-2).  Consumes the six dimension-shift step families through the
-- transport-API modules: slot-A `tateCup_assoc_shiftUp_step`/`tateCup_assoc_shiftDown_step`
-- and the base `tateCup_assoc_zero_zero_zero` + predicate `isTateCupAssoc_iff` from
-- `groupCohomology.TateAssocSlotA`; slot-B `isTateCupAssoc_shift_mid_up` and
-- `tateCup_assoc_shiftUp_step` from `groupCohomology.TateAssocShiftUpB`; slot-B
-- `isTateCupAssoc_shift_mid_down` above; slot-C `isTateCupAssoc_shift_right_up`/`_down`
-- from `groupCohomology.TateAssocShiftRight`.  Identical mathematical content to the legacy copy.
/-- **Associativity of the Tate cup product holds at every triple**, predicate
form. Triple integer induction (`Int.induction_on` in each of `p`, `q`, `r`)
from the base case `tateCup_assoc_zero_zero_zero` (bidegree `(0,0,0)`) using the
three dimension-shift step families: slot `A` via
`tateCup_assoc_shiftUp_step`/`tateCup_assoc_shiftDown_step`, slot `B` via
`isTateCupAssoc_shift_mid_up`/`isTateCupAssoc_shift_mid_down`, and slot `C` via
`isTateCupAssoc_shift_right_up`/`isTateCupAssoc_shift_right_down`.  The iterated
Tate connecting isomorphisms are bijective in every degree, so each step is a
biconditional/degree transport with no added hypotheses. -/
theorem isTateCupAssoc_all (p q r : ℤ) (A B C : Rep k G) :
    IsTateCupAssoc (k := k) (G := G) A B C p q r := by
  -- Base case at `(0,0,0)`, in predicate form.
  have base000 : ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C 0 0 0 :=
    fun A B C => (isTateCupAssoc_iff A B C 0 0 0).mpr (tateCup_assoc_zero_zero_zero A B C)
  -- Slot-`A` shifts (as `∀ A B C` transports of the per-module biconditionals):
  -- to move `p → p+1`, apply the `mpr` at `shiftUp A`; `p → p-1`, at `shiftDown A`.
  have stepA_up : ∀ (p q r : ℤ), (∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r) →
      ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C (p + 1) q r := by
    intro p q r ih A B C
    exact (tateCup_assoc_shiftUp_step A B C p q r).mpr (ih (TateCohomology.shiftUp A) B C)
  have stepA_down : ∀ (p q r : ℤ),
      (∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r) →
      ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C (p - 1) q r := by
    intro p q r ih A B C
    exact (tateCup_assoc_shiftDown_step A B C p q r).mpr (ih (TateCohomology.shiftDown A) B C)
  -- Induction over `p` at `(p, 0, 0)`.
  have allP : ∀ p : ℤ, ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p 0 0 := by
    intro p
    induction p using Int.induction_on with
    | zero => exact base000
    | succ i ih => exact stepA_up (i : ℤ) 0 0 ih
    | pred i ih => exact stepA_down (-(i : ℤ)) 0 0 ih
  -- Induction over `q` at `(p, q, 0)`, using the slot-`B` steps.
  have allQ : ∀ p q : ℤ, ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q 0 := by
    intro p q
    induction q using Int.induction_on with
    | zero => exact allP p
    | succ i ih => intro A B C; exact isTateCupAssoc_shift_mid_up p (i : ℤ) 0 ih A B C
    | pred i ih => intro A B C; exact isTateCupAssoc_shift_mid_down p (-(i : ℤ)) 0 ih A B C
  -- Induction over `r` at `(p, q, r)`, using the slot-`C` steps.
  have allR : ∀ p q r : ℤ, ∀ A B C : Rep k G, IsTateCupAssoc (k := k) (G := G) A B C p q r := by
    intro p q r
    induction r using Int.induction_on with
    | zero => exact allQ p q
    | succ i ih => intro A B C; exact isTateCupAssoc_shift_right_up p q (i : ℤ) ih A B C
    | pred i ih => intro A B C; exact isTateCupAssoc_shift_right_down p q (-(i : ℤ)) ih A B C
  exact allR p q r A B C

-- blueprint.tex cup:tate (Prop. 2.13): associativity.
-- Public final conclusion migrated here from `TateAssocShiftDown.lean:605`
-- (elab-api-m4-2).  Identical mathematical content; the only change is that the
-- trailing degree cast is written with the transport-API `tateDegCast` instead of the
-- inline `eqToHom (by rw …)` (bridged to the predicate's `eqToHom` form via
-- `tateDegCast_eq_eqToHom`, which is `rfl`).
/-- **Associativity** of the Tate cup product in all integer degrees, for the
canonical pairings into iterated tensor products. Writing `⌣` for `tateCup` on the
identity pairings, the two bracketings `(α ⌣ β) ⌣ γ` and `α ⌣ (β ⌣ γ)` agree
after transporting along the tensor associator (`α_` in `Rep k G`, giving the map
`Ĥ((A ⊗ B) ⊗ C) ≅ Ĥ(A ⊗ (B ⊗ C))` via `tateCohomologyFunctor`, and `α_` in
`ModuleCat k` on the source) and the degree reassociation `(p + q) + r = p + (q + r)`. -/
theorem tateCup_assoc (A B C : Rep k G) (p q r : ℤ) :
    MonoidalCategory.tensorHom
        (tateCup (k:=k) (G:=G) A B (A ⊗ B) (𝟙 (A ⊗ B)) p q) (𝟙 (tateCohomology C r)) ≫
        tateCup (k:=k) (G:=G) (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) (p + q) r =
      (α_ (tateCohomology A p) (tateCohomology B q) (tateCohomology C r)).hom ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (tateCup (k:=k) (G:=G) B C (B ⊗ C) (𝟙 (B ⊗ C)) q r) ≫
        tateCup (k:=k) (G:=G) A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C))) p (q + r) ≫
        (tateCohomologyFunctor (p + (q + r))).map (α_ A B C).inv ≫
        tateDegCast ((A ⊗ B) ⊗ C : Rep k G) (show (p + (q + r) : ℤ) = (p + q) + r by ring) := by
  rw [tateDegCast_eq_eqToHom]
  exact (isTateCupAssoc_iff A B C p q r).mp (isTateCupAssoc_all p q r A B C)

end groupCohomology
