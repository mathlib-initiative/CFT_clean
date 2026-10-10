/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateUniqueness


/-!
# Transport API for degree-cast / seam elaboration cost

This module implements the binding transport API specified in
`tasks/sources/TRANSPORT-API.md`.  Its purpose is to give a small, named surface
for the degree-cast and seam-transport patterns that were inlined ~126 + ~41
times across `CFT/Cup/TateAssocZero.lean` and `CFT/Cup/TateAssocShiftDown.lean`,
so that the cup-associativity modules can be rewritten against cheap symbols
rather than re-elaborating `eqToHom (congrArg (tateCohomology _) _)` chains and
inline functorial folds.

The groups follow the spec:

* **(A)** `tateDegCast` — the single degree-cast symbol, with `refl`/`trans`
  fusion (`@[simp]`) giving `simp` a normal form.
* **(B)** `tateCup_degCast_left` / `tateCup_degCast_right` — commutation of the
  Tate cup with a degree cast on either input slot (replaces the inline
  `hcupdeg` copies).
* **(E)** `tateCup_comp_map` (functorial fold on the target) and
  `tateCup_map_comp` (source-side naturality) — replaces the ~41 inline
  `hcup.functorial` haves.
* **(F)** `tateCup_delta_left_seam` / `tateCup_delta_right_seam` — the two
  `δ`-cup seam-transport identities for the *concrete* `tateCup` family, stated
  through `tateDegCast` (subsumes the four shift-specialized δ-cup lemmas; the
  right mirror carries the `(-1)^p` sign).

Group (C) of the spec is usage guidance (retire inline copies of
`tateCohomologyFunctor_map_eqToHom` / `tateδ_eqToHom`); those lemmas already
exist in `groupCohomology` (`TateUniqueness`) and are reused directly.

* **(G)** `tateBracketComposite_lhs` / `tateBracketComposite_rhs` — the two
  first-slot `shiftDown A` associativity bracket composites, packaged as opaque
  `@[irreducible]` wrappers with one controlled-unfold lemma per side
  (`tateBracketComposite_lhs_unfold` / `_rhs_unfold`).  These are the two
  composites that the slot-A associativity step reconciles; wrapping them as two
  named symbols keeps the step-lemma *statements* cheap (two symbols instead of
  two 6-factor cast-laden chains), which is what evaporates the 16M block.  All
  degree bookkeeping is carried by `tateDegCast` in place of the inline
  `eqToHom (congrArg (tateCohomology _) _)` casts; the `shiftDown*` pairing
  substrate (`shiftDown`, `shiftDownPairingLeft`, `shiftDownMap`) is available
  transitively through the `TateUniqueness` import.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/TateUniqueness.lean` does.
noncomputable local instance fintypeOfFiniteTransportApi : Fintype G := Fintype.ofFinite G

/-! ## (A) The degree-cast symbol `tateDegCast` -/

-- blueprint.tex cup:tate (Prop. 2.13): transport of Tate cohomology along a
-- degree equality.  This is the single named form for the ~126 inline
-- `eqToHom (congrArg (tateCohomology X) h)` occurrences (TRANSPORT-API.md (A)).
/-- The Tate-cohomology **degree cast**: transport `Ĥᵃ(G, X) ⟶ Ĥᵇ(G, X)` along a
proof `h : a = b`.  A thin, named wrapper over
`eqToHom (congrArg (tateCohomology X) h)` so that `simp` gets a normal form and
`congrArg`-motive re-elaboration is avoided. -/
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, a relabel
-- of `eqToHom (congrArg (tateCohomology X) h)` with no data of its own.
@[implicit_reducible]
noncomputable def tateDegCast (X : Rep k G) {a b : ℤ} (h : a = b) :
    tateCohomology X a ⟶ tateCohomology X b :=
  eqToHom (congrArg (tateCohomology X) h)

@[simp]
lemma tateDegCast_refl (X : Rep k G) {a : ℤ} (h : a = a) :
    tateDegCast X h = 𝟙 (tateCohomology X a) := by
  simp [tateDegCast]

@[simp]
lemma tateDegCast_trans (X : Rep k G) {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) :
    tateDegCast X h₁ ≫ tateDegCast X h₂ = tateDegCast X (h₁.trans h₂) := by
  subst h₁; subst h₂; simp [tateDegCast]

/-- Unfold `tateDegCast` to the raw `eqToHom` form (for bridging legacy proofs
during migration). -/
lemma tateDegCast_eq_eqToHom (X : Rep k G) {a b : ℤ} (h : a = b) :
    tateDegCast X h = eqToHom (congrArg (tateCohomology X) h) := rfl

/-! ## (B) Cup vs. degree-cast commutation -/

-- blueprint.tex cup:tate (Prop. 2.13): naturality of the cup in the degree
-- bookkeeping on the first slot (TRANSPORT-API.md (B); the inline `hcupdeg`).
/-- **Left-slot cast commutation.** Pre-composing the Tate cup with a degree cast
on the first input equals post-composing with the induced target cast. -/
theorem tateCup_degCast_left (X Y Z : Rep k G) (φ : X ⊗ Y ⟶ Z)
    {d d' : ℤ} (hd : d = d') (e : ℤ) :
    (tateDegCast X hd ⊗ₘ 𝟙 (tateCohomology Y e)) ≫ tateCup X Y Z φ d' e
      = tateCup X Y Z φ d e ≫ tateDegCast Z (show d + e = d' + e by rw [hd]) := by
  subst hd
  simp

-- blueprint.tex cup:tate (Prop. 2.13): naturality of the cup in the degree
-- bookkeeping on the second slot (TRANSPORT-API.md (B)).
/-- **Right-slot cast commutation.** Pre-composing the Tate cup with a degree
cast on the second input equals post-composing with the induced target cast. -/
theorem tateCup_degCast_right (X Y Z : Rep k G) (φ : X ⊗ Y ⟶ Z)
    (d : ℤ) {e e' : ℤ} (he : e = e') :
    (𝟙 (tateCohomology X d) ⊗ₘ tateDegCast Y he) ≫ tateCup X Y Z φ d e'
      = tateCup X Y Z φ d e ≫ tateDegCast Z (show d + e = d + e' by rw [he]) := by
  subst he
  simp

/-! ## (E) Functorial fold and source-side naturality -/

-- blueprint.tex cup:tate (Prop. 2.13) (i): the target-side functorial fold,
-- `IsTateCup.functorial` with `fA = fB = 𝟙` (TRANSPORT-API.md (E)).
/-- **Functorial fold (target side).** Post-composing the cup with the map
induced by `g : C ⟶ C'` folds `g` into the pairing: it equals the cup at the
composed pairing `φ ≫ g`.  Replaces the inline `hcup.functorial` folds. -/
theorem tateCup_comp_map (A B C C' : Rep k G) (φ : A ⊗ B ⟶ C) (g : C ⟶ C')
    (p q : ℤ) :
    tateCup A B C φ p q ≫ (tateCohomologyFunctor (p + q)).map g
      = tateCup A B C' (φ ≫ g) p q := by
  -- Instantiate `IsTateCup.functorial` at `fA = 𝟙`, `fB = 𝟙`, `fC = g` and
  -- `φ' = φ ≫ g`; the commuting square `(𝟙 ⊗ₘ 𝟙) ≫ (φ ≫ g) = φ ≫ g` is trivial.
  have h := (tateCup_isTateCup (k := k) (G := G)).functorial (𝟙 A) (𝟙 B) g φ (φ ≫ g)
    (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) p q
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
  exact h.symm

-- blueprint.tex cup:tate (Prop. 2.13) (i): full source-side naturality,
-- `IsTateCup.functorial` with `fC = 𝟙` (TRANSPORT-API.md (E)).
/-- **Source-side naturality.** Pre-composing the cup with the tensor of the
maps induced by `fA : A ⟶ A'`, `fB : B ⟶ B'` equals the cup at the pulled-back
pairing `(fA ⊗ₘ fB) ≫ φ'`. -/
theorem tateCup_map_comp (A A' B B' C : Rep k G) (fA : A ⟶ A') (fB : B ⟶ B')
    (φ' : A' ⊗ B' ⟶ C) (p q : ℤ) :
    ((tateCohomologyFunctor p).map fA
          ⊗ₘ (tateCohomologyFunctor q).map fB)
        ≫ tateCup A' B' C φ' p q
      = tateCup A B C (MonoidalCategory.tensorHom fA fB ≫ φ') p q := by
  -- Instantiate `IsTateCup.functorial` at `fC = 𝟙 C` and `φ = (fA ⊗ₘ fB) ≫ φ'`;
  -- the commuting square holds by `Category.comp_id`.
  have h := (tateCup_isTateCup (k := k) (G := G)).functorial fA fB (𝟙 C)
    (MonoidalCategory.tensorHom fA fB ≫ φ') φ' (by rw [Category.comp_id]) p q
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-! ## (F) Abstract δ-cup seam transport -/

-- blueprint.tex cup:tate (Prop. 2.13) (iii): first-slot δ-compatibility for the
-- concrete `tateCup`, restated through `tateDegCast` (TRANSPORT-API.md (F)).
/-- **Left seam transport.** The first-slot `δ`-compatibility `δ(α″ ∪ β) =
(δα″) ∪ β` for the concrete Tate cup family, with the degree bookkeeping
`(p + q) + 1 = (p + 1) + q` carried by `tateDegCast`. -/
theorem tateCup_delta_left_seam {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
          (𝟙 (tateCohomology B q))
        ≫ tateCup SA.X₁ B SC.X₁ φ' (p + 1) q
      = tateCup SA.X₃ B SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q)
          ≫ tateDegCast SC.X₁ (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring) := by
  -- `tateDegCast` is definitionally `eqToHom (congrArg …)`, and any two
  -- `eqToHom`s with the same endpoints agree by proof irrelevance, so this is
  -- exactly the `delta_left` clause of `tateCup_isTateCup`.
  rw [tateDegCast_eq_eqToHom]
  exact (tateCup_isTateCup (k := k) (G := G)).delta_left hSA hSC B φ φ' φ''
    _hφ' _hφ'' p q

-- blueprint.tex cup:tate (Prop. 2.13) (iv): second-slot δ-compatibility for the
-- concrete `tateCup`, restated through `tateDegCast`; the `(-1)^p` sign is the
-- `Linear k` scalar action (TRANSPORT-API.md (F), right mirror).
/-- **Right seam transport (signed).** The second-slot `δ`-compatibility
`(-1)ᵖ δ(α ∪ β″) = α ∪ (δβ″)` for the concrete Tate cup family, with the degree
bookkeeping `(p + q) + 1 = p + (q + 1)` carried by `tateDegCast`. -/
theorem tateCup_delta_right_seam (A : Rep k G) {SB SC : ShortComplex (Rep k G)}
    (hSB : SB.ShortExact) (hSC : SC.ShortExact)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂) (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCup A SB.X₃ SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q)
          ≫ tateDegCast SC.X₁ (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring))
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
            (TateCohomology.δ hSB q)
          ≫ tateCup A SB.X₁ SC.X₁ φ' p (q + 1) := by
  -- Same as the left mirror: `tateDegCast` unfolds to the `eqToHom` used in the
  -- `delta_right` clause of `tateCup_isTateCup` (proof irrelevance on the
  -- endpoint equality); the `(-1)^p` sign is carried unchanged.
  rw [tateDegCast_eq_eqToHom]
  exact (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC φ φ' φ''
    _hφ' _hφ'' p q

/-! ## (G) Associativity bracket composites (opaque wrappers) -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step
-- (mpr), left-bracketing composite (TRANSPORT-API.md (G); mirrors
-- `tateCup_assoc_shiftDown_core_lhs`, TateAssocZero.lean:548, with the inline
-- `eqToHom` cast replaced by `tateDegCast`).
/-- **LHS (left-bracketing) `shiftDown`-A bracket composite.** The fully
transported first-slot `shiftDown A` left-bracketing associativity composite,
landing in `Ĥ^{(((p-1)+q)+1)+r} (shiftDown ((A⊗B)⊗C))`.  Kept `@[irreducible]`
so that the slot-A step-lemma statements see a single symbol rather than this
6-factor cast-laden chain; unfold with `tateBracketComposite_lhs_unfold`. -/
@[irreducible] noncomputable def tateBracketComposite_lhs (A B C : Rep k G)
    (p q r : ℤ) :=
    tensorHom (tateCup (k:=k) (G:=G) (TateCohomology.shiftDown A) B
            (TateCohomology.shiftDown A ⊗ B)
            (𝟙 (TateCohomology.shiftDown A ⊗ B)) ((p - 1) + 1) q)
          (𝟙 (tateCohomology C r)) ≫
        tensorHom ((tateCohomologyFunctor (((p - 1) + 1) + q)).map
            (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))))
          (𝟙 (tateCohomology C r)) ≫
        tensorHom (tateDegCast (TateCohomology.shiftDown (A ⊗ B : Rep k G))
            (show ((((p - 1) + 1) + q) : ℤ) = ((p - 1) + q) + 1 by ring))
          (𝟙 (tateCohomology C r)) ≫
        tateCup (k:=k) (G:=G) (TateCohomology.shiftDown (A ⊗ B)) C
            (TateCohomology.shiftDown (A ⊗ B) ⊗ C)
            (𝟙 (TateCohomology.shiftDown (A ⊗ B) ⊗ C)) (((p - 1) + q) + 1) r ≫
        (tateCohomologyFunctor ((((p - 1) + q) + 1) + r)).map
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)))

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step
-- (mpr), right-bracketing composite (TRANSPORT-API.md (G); mirrors
-- `tateCup_assoc_shiftDown_core_rhs`, TateAssocZero.lean:577, with the inline
-- `eqToHom` cast replaced by `tateDegCast`).
/-- **RHS (right-bracketing) `shiftDown`-A bracket composite.** The fully
transported first-slot `shiftDown A` right-bracketing associativity composite,
with the associator bridge `map (shiftDownMap (α_ A B C).inv)` folded in so that
it lands in the *same* object `Ĥ^{(((p-1)+q)+1)+r} (shiftDown ((A⊗B)⊗C))` as
`tateBracketComposite_lhs`.  Kept `@[irreducible]`; unfold with
`tateBracketComposite_rhs_unfold`. -/
@[irreducible] noncomputable def tateBracketComposite_rhs (A B C : Rep k G)
    (p q r : ℤ) :=
    (α_ (tateCohomology (TateCohomology.shiftDown A) ((p - 1) + 1))
          (tateCohomology B q) (tateCohomology C r)).hom ≫
      tensorHom (𝟙 (tateCohomology (TateCohomology.shiftDown A) ((p - 1) + 1)))
        (tateCup (k:=k) (G:=G) B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
      tateCup (k:=k) (G:=G) (TateCohomology.shiftDown A) (B ⊗ C : Rep k G)
          (TateCohomology.shiftDown A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (TateCohomology.shiftDown A ⊗ (B ⊗ C) : Rep k G)) ((p - 1) + 1) (q + r) ≫
      (tateCohomologyFunctor (((p - 1) + 1) + (q + r))).map
        (shiftDownPairingLeft A (B ⊗ C : Rep k G) (A ⊗ (B ⊗ C) : Rep k G)
          (𝟙 (A ⊗ (B ⊗ C) : Rep k G))) ≫
      (tateCohomologyFunctor (((p - 1) + 1) + (q + r))).map
        (shiftDownMap (α_ A B C).inv) ≫
      tateDegCast (TateCohomology.shiftDown ((A ⊗ B) ⊗ C : Rep k G))
        (show ((((p - 1) + 1) + (q + r)) : ℤ) = (((p - 1) + q) + 1) + r by ring)

-- **Controlled unfold lemmas (G).** Each `@[irreducible]` wrapper above carries a
-- Lean-generated equation lemma (`.eq_1` / `.eq_def`) whose right-hand side is the
-- wrapper's body — the explicit transported bracket composite — *verbatim*.  We
-- re-export those equation lemmas under stable names as the controlled-unfold
-- lemmas the slot-A migration consumes.  Aliasing (rather than re-stating the
-- 6-factor chain in a fresh theorem statement) is deliberate: re-elaborating the
-- right-bracketing chain against a fresh statement exceeds the default heartbeat
-- budget, which is exactly the elaboration pathology the wrapper is designed to
-- remove; the equation lemma re-uses the already-elaborated body and so stays
-- cheap, keeping this module free of `maxHeartbeats` overrides.

/-- **Controlled unfold (LHS).** `tateBracketComposite_lhs` equals its explicit
transported left-bracketing composite (the wrapper's body, verbatim). -/
alias tateBracketComposite_lhs_unfold := tateBracketComposite_lhs.eq_def

/-- **Controlled unfold (RHS).** `tateBracketComposite_rhs` equals its explicit
transported right-bracketing composite (the wrapper's body, verbatim). -/
alias tateBracketComposite_rhs_unfold := tateBracketComposite_rhs.eq_def

/-! ## (F′) `shiftDown` short-complex object/`δ` seam

The slot-A `shiftDown` step lemmas repeatedly cross the *semireducible junction*
`(shiftDownShortComplex A).X₁ = shiftDown A` (and the `.X₃ = A` mirror): the
connecting map `TateCohomology.δ (shiftDownShortComplex_shortExact A) n` has domain
`tateCohomology (shiftDownShortComplex A).X₃ n` and codomain
`tateCohomology (shiftDownShortComplex A).X₁ (n+1)`, whereas the associator /
tensor legs of the step proofs are stated over `tateCohomology A n` and
`tateCohomology (shiftDown A) (n+1)`.  Reconciling these by `isDefEq` requires
`whnf`-ing through `ShortComplex.mk`, and the term-mode `Eq.trans`/`congrArg`
folds in the step proofs re-incur that check dozens of times — this is the cost
that forces the 4M/16M `maxHeartbeats` overrides (TRANSPORT-API.md; ELABORATION.md
technique 1).

The following lemmas *own* that defeq once.  `shiftDownShortComplex_X₁`/`_X₃`
expose the object identifications as named `rw` targets, and `tateShiftDownδ`
packages the connecting map with its clean `shiftDown A` codomain **in its own
signature**, so downstream statements and proofs are syntactically already in
`shiftDown A` form and never `whnf` the `ShortComplex.mk` junction. -/

-- blueprint.tex foundations:dim-shift (Prop.): `A₋₁ = ker ν = shiftDown A` is the
-- source of the defining short complex, i.e. its `X₁`.  Definitional, but named
-- so `rw` can substitute the junction explicitly (TRANSPORT-API.md (F′)).
/-- **Object seam (source).** The `X₁` term of `shiftDownShortComplex A` is
`shiftDown A` (definitional; named as a `rw` target owning the junction). -/
@[simp] lemma shiftDownShortComplex_X₁ (A : Rep k G) :
    (TateCohomology.shiftDownShortComplex A).X₁ = TateCohomology.shiftDown A := rfl

-- blueprint.tex foundations:dim-shift (Prop.): the quotient term of the defining
-- short complex is `A` itself, i.e. its `X₃`.
/-- **Object seam (quotient).** The `X₃` term of `shiftDownShortComplex A` is
`A` (definitional; named as a `rw` target owning the junction). -/
@[simp] lemma shiftDownShortComplex_X₃ (A : Rep k G) :
    (TateCohomology.shiftDownShortComplex A).X₃ = A := rfl

-- blueprint.tex foundations:dim-shift (Prop.): the Tate connecting map of the
-- shift-down SES, packaged with its `shiftDown A` codomain in the signature so
-- the junction defeq is owned here once (TRANSPORT-API.md (F′); ELABORATION.md 1).
/-- **`δ` seam.** The Tate connecting map of the shift-down short exact sequence
`0 → shiftDown A → Ind_G(A) → A → 0`, stated with its **clean** domain
`tateCohomology A n` and codomain `tateCohomology (shiftDown A) (n+1)`.  This is
definitionally `TateCohomology.δ (shiftDownShortComplex_shortExact A) n` (whose raw
codomain is `tateCohomology (shiftDownShortComplex A).X₁ (n+1)`), but the clean
signature means every downstream statement/proof written over `tateShiftDownδ`
is already in `shiftDown A` form and never re-checks the `ShortComplex.mk`
junction by `whnf`.  Unfold to the raw form with `tateShiftDownδ_eq`.

**`@[irreducible]` is essential** (see the attribute below): without it,
unification while elaborating downstream statements/proofs — e.g. resolving the
`α_ _ _ _` objects in `associator_naturality` — `whnf`s `tateShiftDownδ` back to
`TateCohomology.δ …` and thereby re-derives exactly the `.X₁` junction the seam is meant to
own (measured: an `associator_naturality` step in the ported
`tateCup_assoc_shiftDown_step_mpr_rhs` `whnf`-timed-out at 800k with the def
semireducible, and elaborates cheaply once it is irreducible). -/
noncomputable def tateShiftDownδ (A : Rep k G) (n : ℤ) :
    tateCohomology A n
      ⟶ tateCohomology (TateCohomology.shiftDown A) (n + 1) :=
  TateCohomology.δ (TateCohomology.shiftDownShortComplex_shortExact A) n

/-- **`δ`-seam unfold.** `tateShiftDownδ` is definitionally the raw shift-down
connecting map; this bridges legacy proofs stated over `TateCohomology.δ`.  Proved before
`tateShiftDownδ` is sealed `@[irreducible]`, so `rfl` still sees through it. -/
lemma tateShiftDownδ_eq (A : Rep k G) (n : ℤ) :
    tateShiftDownδ A n
      = TateCohomology.δ (TateCohomology.shiftDownShortComplex_shortExact A) n := rfl

-- Seal the seam so downstream unification never `whnf`s it back through the
-- `ShortComplex.mk` junction (ELABORATION.md technique 1 / 12).
attribute [irreducible] tateShiftDownδ

/-! ## (A″) The dual shift-**up** `δ`-seam `tateShiftUpδ`

Dual to `tateShiftDownδ`: the slot-A upward associativity combine
(`TateAssocShiftUpA`) crosses the *shift-up* short-complex junction
`(shiftUpShortComplex A).X₃ = shiftUp A` / `.X₁ = A` the same way the slot-A
downward machinery crosses the shift-down junction.  There was no shift-up seam
symbol, so the upward tail lemmas had to make `shiftUp`/`shiftUpShortComplex`
locally reducible and re-`whnf` the `ShortComplex.mk` junction on every `rw`
(the `1.6M` overrides in `TateAssocShiftUpA`).  This symbol owns that junction
once (ELABORATION.md technique 1), exactly as `tateShiftDownδ` does for the
downward side. -/

-- The `X₁`/`X₃` object-seam simp lemmas for `shiftUpShortComplex` already live in
-- `groupCohomology.Functorial` (`shiftUpShortComplex_X₁`/`_X₃`); reuse them from there
-- rather than redeclaring here (they are not needed inside this module).

-- blueprint.tex foundations:dim-shift (Prop.); foundations:tate-les (Thm. 1.12):
-- the Tate connecting map of the shift-up SES `0 → A → Ind_G(A) → shiftUp A → 0`,
-- packaged with its clean domain/codomain in the signature so the junction defeq
-- is owned here once (dual to `tateShiftDownδ`; ELABORATION.md technique 1).
/-- **Dual `δ` seam.** The Tate connecting map of the shift-**up** short exact
sequence `0 → A → Ind_G(A) → shiftUp A → 0`, stated with its **clean** domain
`tateCohomology (shiftUp A) n` and codomain `tateCohomology A (n+1)`.  This is
definitionally `TateCohomology.δ (shiftUpShortComplex_shortExact A) n` (whose raw domain is
`tateCohomology (shiftUpShortComplex A).X₃ n`), but the clean signature means
downstream statements/proofs written over `tateShiftUpδ` are already in
`shiftUp A` form and never re-`whnf` the `ShortComplex.mk` junction.  Unfold to
the raw form with `tateShiftUpδ_eq`.  Sealed `@[irreducible]` for the same reason
as `tateShiftDownδ`. -/
noncomputable def tateShiftUpδ (A : Rep k G) (n : ℤ) :
    tateCohomology (TateCohomology.shiftUp A : Rep k G) n
      ⟶ tateCohomology A (n + 1) :=
  TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact A) n

/-- **Dual `δ`-seam unfold.** `tateShiftUpδ` is definitionally the raw shift-up
connecting map; bridges legacy proofs stated over `TateCohomology.δ`.  Proved before
`tateShiftUpδ` is sealed `@[irreducible]`, so `rfl` still sees through it. -/
lemma tateShiftUpδ_eq (A : Rep k G) (n : ℤ) :
    tateShiftUpδ A n
      = TateCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact A) n := rfl

attribute [irreducible] tateShiftUpδ

-- blueprint.tex foundations:tate-les (Thm. 1.12): `δ` is natural, in seam form.
-- Owns the shift-up `.X₁`/`.X₃` junction once (dual to `tateShiftDownδ_naturality`).
/-- **Dual seam `δ`-naturality.** The shift-up connecting map, packaged as
`tateShiftUpδ`, is natural across a `G`-module map `f : A ⟶ B`: its source-side
transport is `shiftUpMap f`.  No added hypotheses. -/
@[reassoc]
theorem tateShiftUpδ_naturality {A B : Rep k G} (f : A ⟶ B) (n : ℤ) :
    (tateCohomologyFunctor n).map (TateCohomology.shiftUpMap f)
          ≫ tateShiftUpδ B n
      = tateShiftUpδ A n ≫ (tateCohomologyFunctor (n + 1)).map f := by
  -- Mathlib's `δ` naturality at the shift-up ladder `shiftUpShortComplexHom f` (an
  -- `implicit_reducible` record, so `τ₁ = f` and `τ₃ = shiftUpMap f` are seen directly).
  rw [tateShiftUpδ_eq, tateShiftUpδ_eq]
  exact (TateCohomology.δ_naturality (TateCohomology.shiftUpShortComplex_shortExact A)
    (TateCohomology.shiftUpShortComplex_shortExact B)
    (TateCohomology.shiftUpShortComplexHom f) n).symm

-- blueprint.tex foundations:dim-shift: the shift-up connecting map is an iso.
-- Seam-level `IsIso`, generic in `A` (ELABORATION.md technique 1/13b): the middle
-- `Ind_G(A)` is Tate-acyclic (`isZero_tateCohomology_ind_full`).
/-- **Dual seam-level `δ`-iso.** The shift-up connecting map, packaged as
`tateShiftUpδ`, is an isomorphism `Ĥⁿ(shiftUp A) ≅ Ĥⁿ⁺¹(A)`.  Stated generically
so consumers apply it at any object (including nested tensors) without a
nested-tensor `whnf`. -/
theorem isIso_tateShiftUpδ (A : Rep k G) (n : ℤ) : IsIso (tateShiftUpδ A n) := by
  rw [tateShiftUpδ_eq]
  exact isIso_tateδ_of_acyclic_middle (TateCohomology.shiftUpShortComplex_shortExact A)
    (fun m => TateCohomology.isZero_tateCohomology_ind_full A m) n

-- blueprint.tex foundations:tate-les (Thm. 1.12): the shift-up connecting map
-- commutes with the `eqToHom` degree transports on its two ends (dual seam form
-- of `tateδ_eqToHom`).  Used to reconcile the `p+q+r` / `p+(q+r)` bookkeeping.
/-- **Dual `δ`-seam degree transport.** For `h : a = b`, `tateShiftUpδ` commutes
with the `eqToHom` degree casts on its `shiftUp A` domain and `A` codomain. -/
lemma tateShiftUpδ_eqToHom (A : Rep k G) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (tateCohomology (TateCohomology.shiftUp A : Rep k G)) h)
        ≫ tateShiftUpδ A b
      = tateShiftUpδ A a
        ≫ eqToHom (congrArg (tateCohomology A)
            (show a + 1 = b + 1 by rw [h])) := by
  subst h; simp

/-! ## (G′) Folded connecting composites for the converse core seam

The converse `shiftDown`-side associativity core reconciliation
(`tateCup_assoc_shiftDown_core_converse`, TateAssocZero.lean) is driven by two
private `Φ`-decomposition helpers `…_core_converse_hL` / `_hR`, each of whose
RHS is the *folded connecting composite* `assocX ≫ Φ`: a 6-factor nested-tensor
chain over `(shiftDown A ⊗ B) ⊗ C` (hL) resp. `shiftDown A ⊗ (B ⊗ C)` (hR),
ended by the common connecting tail `Φ = (tateCohomologyFunctor _).map ((α_ _).hom
≫ shiftDownPairingLeft … ≫ shiftDownMap (α_ _).inv) ≫ tateDegCast …`.  Elaborating
those RHS *at the theorem signature line* times out even at 800000 heartbeats
(measured, elab-api-m3-2 Session 7): the cost is the explicit nested-tensor
object spelled out in the statement type, not the proof body.

Wrapping each RHS as an `@[irreducible]` def (mirroring `tateBracketComposite_lhs`
/ `_rhs`, group (G)) pays that elaboration cost exactly once — here, at the def's
own elaboration — and leaves the core_converse hL/hR seam statements reading a
single symbol on each side.  As in group (G), every degree cast routes through the
transport-API operation `tateDegCast` (TRANSPORT-API.md (A)): the two connecting-tail
casts and the hR-side inner associator degree slide are all `tateDegCast`, not raw
`eqToHom (congrArg (tateCohomology _) _)`.  The controlled-unfold lemmas are
`.eq_def` aliases (re-using the already-elaborated body) rather than freshly
re-stated theorems, so this module stays free of `maxHeartbeats` overrides. -/

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- converse core LHS `Φ`-decomposition target (RHS of
-- `tateCup_assoc_shiftDown_core_converse_hL`, TateAssocZero.lean:1101-1113).
open TateCohomology in
/-- **Converse core connecting composite (LHS side).** The folded
left-bracketing connecting composite `assocX ≫ Φ` landing in
`Ĥ^{(((p-1)+q)+1)+r}(shiftDown ((A⊗B)⊗C))`, equal to the inline RHS of
`tateCup_assoc_shiftDown_core_converse_hL` with its degree cast routed through
the transport-API `tateDegCast` (TRANSPORT-API.md (A)).  Kept `@[irreducible]` so the seam
statement sees one symbol; unfold with `tateConnComposite_converse_lhs_unfold`. -/
@[irreducible] noncomputable def tateConnComposite_converse_lhs
    (A B C : Rep k G) (p q r : ℤ) :=
      (MonoidalCategory.tensorHom
            (tateCup (shiftDown A) B (shiftDown A ⊗ B : Rep k G) (𝟙 (shiftDown A ⊗ B : Rep k G))
              ((p - 1) + 1) q)
            (𝟙 (tateCohomology C r)) ≫
          tateCup (shiftDown A ⊗ B : Rep k G) C ((shiftDown A ⊗ B) ⊗ C : Rep k G)
            (𝟙 ((shiftDown A ⊗ B) ⊗ C : Rep k G))
            (((p - 1) + 1) + q) r) ≫
        ((tateCohomologyFunctor ((((p - 1) + 1) + q) + r)).map
            ((α_ (shiftDown A) B C).hom ≫
              shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
                shiftDownMap (α_ A B C).inv) ≫
          tateDegCast (shiftDown ((A ⊗ B) ⊗ C))
            (show ((((p - 1) + 1) + q) + r : ℤ) = (((p - 1) + q) + 1) + r by ring))

-- blueprint.tex cup:tate (Prop. 2.13): associativity, slot-A shiftDown step (mp),
-- converse core RHS `Φ`-decomposition target (RHS of
-- `tateCup_assoc_shiftDown_core_converse_hR`, TateAssocZero.lean:1175-1190).
open TateCohomology in
/-- **Converse core connecting composite (RHS side).** The folded
right-bracketing connecting composite `assocX ≫ Φ` (associator bridge folded in)
landing in the same object as `tateConnComposite_converse_lhs`, equal to the
inline RHS of `tateCup_assoc_shiftDown_core_converse_hR` with both degree casts
(inner associator slide and connecting tail) routed through the transport-API
`tateDegCast` (TRANSPORT-API.md (A)).  Kept `@[irreducible]`;
unfold with `tateConnComposite_converse_rhs_unfold`. -/
@[irreducible] noncomputable def tateConnComposite_converse_rhs
    (A B C : Rep k G) (p q r : ℤ) :=
      ((α_ (tateCohomology (shiftDown A) ((p - 1) + 1))
            (tateCohomology B q) (tateCohomology C r)).hom ≫
          tensorHom (𝟙 (tateCohomology (shiftDown A) ((p - 1) + 1)))
            (tateCup B C (B ⊗ C : Rep k G) (𝟙 (B ⊗ C : Rep k G)) q r) ≫
          tateCup (shiftDown A) (B ⊗ C : Rep k G) (shiftDown A ⊗ (B ⊗ C) : Rep k G)
            (𝟙 (shiftDown A ⊗ (B ⊗ C) : Rep k G))
            ((p - 1) + 1) (q + r) ≫
          (tateCohomologyFunctor (((p - 1) + 1) + (q + r))).map
            (α_ (shiftDown A) B C).inv ≫
          tateDegCast ((shiftDown A ⊗ B) ⊗ C : Rep k G)
            (show (((p - 1) + 1) + (q + r) : ℤ) = (((p - 1) + 1) + q) + r by ring)) ≫
        ((tateCohomologyFunctor ((((p - 1) + 1) + q) + r)).map
            ((α_ (shiftDown A) B C).hom ≫
              shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
                shiftDownMap (α_ A B C).inv) ≫
          tateDegCast (shiftDown ((A ⊗ B) ⊗ C))
            (show ((((p - 1) + 1) + q) + r : ℤ) = (((p - 1) + q) + 1) + r by ring))

/-- **Controlled unfold (converse core, LHS side).**
`tateConnComposite_converse_lhs` equals its explicit folded connecting composite
(the wrapper's body, verbatim). -/
alias tateConnComposite_converse_lhs_unfold := tateConnComposite_converse_lhs.eq_def

/-- **Controlled unfold (converse core, RHS side).**
`tateConnComposite_converse_rhs` equals its explicit folded connecting composite
(the wrapper's body, verbatim). -/
alias tateConnComposite_converse_rhs_unfold := tateConnComposite_converse_rhs.eq_def

end groupCohomology

