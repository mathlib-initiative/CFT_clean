/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateUniqueness


/-!
# Left-unitality of the Tate cup product (`cup:tate` unitality)

This module isolates the left-unitality cluster of the Tate cup product
(`cup:tate`(ii)): the fundamental class `1 ∈ Ĥ⁰(G, 𝟙_)`, its `chiHom`-shaped
wrapper `oneHom`, the left-unitor cup map `tateLeftUnitorHom`, and the theorem
`tateCup_left_unitor` that cupping with the fundamental class is the identity in
every degree.

This cluster is **independent of the associativity machinery**; per
`tasks/sources/TRANSPORT-API.md` (migration map §4) it was split out verbatim
from `TateAssocShiftDown.lean` so that the associativity files no longer carry
it. Only its import cone changed (now the light `groupCohomology.TateUniqueness`, which
supplies `tateCup`, `tateCup_isTateCup`, `IsTateCup`, `isIso_tateδ_of_acyclic_middle`,
`invariantsCup`/`invariantsBilin`, and the `Foundations` Tate/dimension-shift
API); the mathematical statements are unchanged. No `maxHeartbeats` overrides.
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
noncomputable local instance fintypeOfFiniteTateUnitor : Fintype G := Fintype.ofFinite G

/-- The **fundamental class** `1 ∈ Ĥ⁰(G, 𝟙_)`: the class of the invariant `1 : k`
of the monoidal unit `𝟙_ (Rep k G) = Rep.trivial k G k` (image of `1` under
`Aᴳ ≅ H⁰ ↠ Ĥ⁰`).  This is the general-`k` form of `groupCohomology.tateOne` (the
`k = ℤ` case). -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii): fundamental class 1 ∈ Ĥ⁰(G, 𝟙_)
noncomputable def tateFundamentalClass :
    tateCohomology (𝟙_ (Rep k G)) 0 :=
  (TateCohomology.tateH0ToTateZero (𝟙_ (Rep k G))).hom
    ((groupCohomology.H0Iso (𝟙_ (Rep k G))).inv.hom
      ⟨(1 : k), by rw [Representation.mem_invariants]; intro g; simp⟩)

/-- The morphism `𝟙_ (ModuleCat k) ⟶ Ĥ⁰(G, 𝟙_)` picking out the fundamental
class `tateFundamentalClass` (`1 ↦ 1`), the `chiHom`-shape wrapper used to phrase
"cup with the fundamental class" as a composite of `tateCup`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii): the fundamental class as a hom
noncomputable def oneHom :
    𝟙_ (ModuleCat k) ⟶ tateCohomology (𝟙_ (Rep k G)) 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (tateFundamentalClass (k := k) (G := G)))

/-- Value of `oneHom`: the scalar `r` goes to `r • tateFundamentalClass`.  The consumer-facing
API of `oneHom` (its `ModuleCat.ofHom`/`toSpanSingleton` construction need not be unfolded). -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii): the fundamental class as a hom
theorem oneHom_apply (r : k) :
    oneHom (k := k) (G := G) r = r • tateFundamentalClass (k := k) (G := G) :=
  rfl

/-- The **left-unitor cup map** `μ_B(q) : Ĥᵍ(G,B) ⟶ Ĥ⁰⁺ᵍ(G,B)`: cup with the
fundamental class `1 ∈ Ĥ⁰(G, 𝟙_)` at bidegree `(0, q)` via the left unitor
`λ_ B : 𝟙_ ⊗ B ⟶ B`, *without* the final degree-correcting `eqToHom`.  The
left-unitality theorem `tateCup_left_unitor` is exactly the statement that
`μ_B(q)` equals `eqToHom (Ĥᵍ(B) = Ĥ⁰⁺ᵍ(B))`, i.e. the identity up to the degree
coercion `0 + q = q`. -/
-- blueprint.tex cup:tate (Prop. 2.13): 1 ∪ (-) as a map, pre-coercion
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- composite `(λ_ _).inv ≫ (oneHom ▷ _) ≫ tateCup _ _ _ (λ_ B).hom 0 q` of known maps.
@[implicit_reducible]
noncomputable def tateLeftUnitorHom (B : Rep k G) (q : ℤ) :
    tateCohomology B q ⟶ tateCohomology B (0 + q) :=
  (λ_ (tateCohomology B q)).inv ≫
    MonoidalCategory.whiskerRight (oneHom (k := k) (G := G))
      (tateCohomology B q) ≫
    tateCup (𝟙_ (Rep k G)) B B (λ_ B).hom 0 q

/-- **Left-unitality of the Tate cup product in degree `(0,0)`** (`cup:tate`
unitality, base case).  Cup with the fundamental class `1 ∈ Ĥ⁰(G, 𝟙_)` at
bidegree `(0,0)`, using the left unitor `λ_ B : 𝟙_ ⊗ B ⟶ B` as pairing, is the
identity on `Ĥ⁰(G, B)`.

Proof (blueprint `cup:tate`(ii)): this is `IsTateCup.degree_zero` at
`A = 𝟙_`, `C = B`, `φ = (λ_ B).hom`, together with the identification of the
invariants pairing `kᴳ × Bᴳ → Bᴳ`, `(1, b) ↦ b`, as the left unitor
(`invariantsCup`/`invariantsBilin` evaluated at the fixed vector `1`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii): 1 ∪ β = β at bidegree (0,0)
-- Length (rule 6, ~50 lines): necessary — it is `IsTateCup.degree_zero` at `A = 𝟙_` plus two
-- element computations (the invariants pairing at the vector `1` is `b ↦ b`, and `oneHom 1` is
-- the norm-quotient image of `H0Iso⁻¹ 1`), each already reduced to the value lemmas
-- `invariantsCup_apply`/`invariantsBilin_apply_coe`/`oneHom_apply`.  No general lemma remains to
-- extract and no construction is at fault; the strategy (cancel the epi `Ĥ⁰ ↞ H⁰`, then compute
-- on elements) is direct and not circular.
theorem tateCup_left_unitor_zero (B : Rep k G) :
    (λ_ (tateCohomology B 0)).inv ≫
      MonoidalCategory.whiskerRight (oneHom (k := k) (G := G))
        (tateCohomology B 0) ≫
      tateCup (𝟙_ (Rep k G)) B B (λ_ B).hom 0 0 ≫
      eqToHom (show tateCohomology B (0 + 0)
        = tateCohomology B 0 by rw [zero_add])
      = 𝟙 (tateCohomology B 0) := by
  have : Epi (TateCohomology.tateH0ToTateZero B) :=
    (TateCohomology.tateTyingExactRight B).2
  -- The invariant vector `1 ∈ (𝟙_)ᴳ` and its `H⁰` preimage `a₀ = H0Iso⁻¹ ⟨1⟩`.
  set one1 : (𝟙_ (Rep k G)).ρ.invariants :=
    ⟨(1 : k), by rw [Representation.mem_invariants]; intro g; simp⟩ with hone1
  set a₀ : groupCohomology.H0 (𝟙_ (Rep k G)) :=
    (groupCohomology.H0Iso (𝟙_ (Rep k G))).inv one1 with ha₀
  -- Degree-`(0,0)` clause (ii), specialised to `A = 𝟙_`, `C = B`, `φ = λ_ B`.
  have hdz := (tateCup_isTateCup (k := k) (G := G)).degree_zero
    (𝟙_ (Rep k G)) B B (λ_ B).hom
  -- The invariants pairing with the fixed vector `1` is the identity `b ↦ b`.
  have hinv : ∀ b : groupCohomology.H0 B,
      invariantsCup (𝟙_ (Rep k G)) B B (λ_ B).hom (a₀ ⊗ₜ[k] b) = b := by
    intro b
    have hbil : invariantsBilin (𝟙_ (Rep k G)) B B (λ_ B).hom one1
        ((groupCohomology.H0Iso B).hom b) = (groupCohomology.H0Iso B).hom b := by
      apply Subtype.ext
      rw [invariantsBilin_apply_coe, hone1, Rep.hom_hom_leftUnitor,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.lid_apply,
        one_smul]
    rw [invariantsCup_apply, ha₀, Iso.inv_hom_id_apply, hbil, Iso.hom_inv_id_apply]
  -- Reduce `LHS = 𝟙` to `N_B ≫ LHS = N_B` using that `N_B` is epi.
  rw [← cancel_epi (TateCohomology.tateH0ToTateZero B), Category.comp_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
  -- `oneHom 1 = tateFundamentalClass = N_1 a₀`.
  have h1 : oneHom (k := k) (G := G) (1 : 𝟙_ (ModuleCat k))
      = (TateCohomology.tateH0ToTateZero (𝟙_ (Rep k G))) a₀ := by
    rw [ha₀, oneHom_apply, one_smul, tateFundamentalClass]
  -- Element computation, then apply clause (ii) at `a₀ ⊗ₜ b`.
  have hcup : (tateCup (𝟙_ (Rep k G)) B B (λ_ B).hom 0 0)
      ((MonoidalCategory.tensorHom
          (TateCohomology.tateH0ToTateZero (𝟙_ (Rep k G)))
          (TateCohomology.tateH0ToTateZero B)) (a₀ ⊗ₜ[k] b))
      = (TateCohomology.tateH0ToTateZero B)
          (invariantsCup (𝟙_ (Rep k G)) B B (λ_ B).hom (a₀ ⊗ₜ[k] b)) := by
    have := congr($hdz (a₀ ⊗ₜ[k] b))
    simpa only [ModuleCat.comp_apply] using this
  have he : (eqToHom (show tateCohomology B (0 + 0)
      = tateCohomology B 0 by rw [zero_add]))
      = 𝟙 (tateCohomology B 0) := by
    apply eqToHom_refl
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, h1,
    ← ModuleCat.MonoidalCategory.tensorHom_tmul, hcup, hinv, he]
  exact ModuleCat.id_apply _ _

/-- **One dimension-shift step for left-unitality** (`cup:tate`, `delta_right` at
first slot `p = 0`).  For any short exact sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0`,
the left-unitor cup map commutes with the Tate connecting map `TateCohomology.δ`:
`δ ∘ μ_{S.X₁}(q+1) = μ_{S.X₃}(q) ∘ δ` (up to the degree coercion `(0+q)+1 = 0+(q+1)`).

Proof: `IsTateCup.delta_right` at `A = 𝟙_`, `p = 0` (sign `(-1)⁰ = 1`), together
with the interchange law (`whisker_exchange`) and the naturality of the left
unitor (`leftUnitor_inv_naturality`) which transport `λ_` across `δ`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); tn:duality-QZ dimension shift
theorem tateCup_left_unitor_delta_step {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (q : ℤ) :
    TateCohomology.δ hS q ≫ tateLeftUnitorHom S.X₁ (q + 1)
      = tateLeftUnitorHom S.X₃ q ≫ TateCohomology.δ hS (0 + q) ≫
        eqToHom (show tateCohomology S.X₁ ((0 + q) + 1)
          = tateCohomology S.X₁ (0 + (q + 1)) by
            rw [show ((0 + q) + 1 : ℤ) = 0 + (q + 1) by ring]) := by
  have h := (tateCup_isTateCup (k := k) (G := G)).delta_right
    (𝟙_ (Rep k G)) hS hS (λ_ S.X₂).hom (λ_ S.X₁).hom (λ_ S.X₃).hom
    (by simp [MonoidalCategory.id_tensorHom])
    (by simp [MonoidalCategory.id_tensorHom]) 0 q
  rw [show ((-1 : k) ^ (0 : ℤ).natAbs) = 1 by norm_num, one_smul,
    MonoidalCategory.id_tensorHom] at h
  simp only [tateLeftUnitorHom, Category.assoc]
  rw [h, ← Category.assoc (MonoidalCategory.whiskerRight (oneHom (k := k) (G := G))
      (tateCohomology S.X₃ q)),
    ← MonoidalCategory.whisker_exchange, Category.assoc,
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- **Left-unitality of the Tate cup product in every degree** (`cup:tate`
unitality).  Cup with the fundamental class `1 ∈ Ĥ⁰(G, 𝟙_)` at bidegree `(0,q)`,
using the left unitor `λ_ B : 𝟙_ ⊗ B ⟶ B` as pairing, is the identity on
`Ĥᵍ(G, B)` for every integer `q`.

Proof (blueprint `cup:tate`): the base case `q = 0` is
`tateCup_left_unitor_zero`; the general case follows by dimension shift, using
`IsTateCup.delta_right` at first slot `p = 0` (sign `(-1)^0 = 1`) and the
naturality of the left unitor to transport the identity across the connecting
isomorphisms `TateCohomology.δ` (up for `q ≥ 0`, down for `q < 0`), the same template as
`tateCup_zero_negOne_of_acyclic_middle`.  This is the specialisation that the
`cyclic-5-2-1-1` consumer needs at `k = ℤ`, `B = A`, with
`tateFundamentalClass = groupCohomology.tateOne`. -/
-- blueprint.tex cup:tate (Prop. 2.13): 1 ∪ β = β in all degrees
-- Length (rule 6, ~75 lines): necessary — an `Int.induction_on` with a base case and two
-- dimension-shift directions (shift-up resp. shift-down, cancelling `δ` on opposite sides).  The
-- reusable pieces are already lemmas: the one-step identity `tateCup_left_unitor_delta_step` and
-- the `eqToHom`/`δ` bookkeeping `tateδ_eqToHom` (reused here instead of the source's inline copy);
-- what remains is the induction itself.  Not circular: the base case is
-- `tateCup_left_unitor_zero`, the steps only use `delta_right`.
theorem tateCup_left_unitor (B : Rep k G) (q : ℤ) :
    (λ_ (tateCohomology B q)).inv ≫
      MonoidalCategory.whiskerRight (oneHom (k := k) (G := G))
        (tateCohomology B q) ≫
      tateCup (𝟙_ (Rep k G)) B B (λ_ B).hom 0 q ≫
      eqToHom (show tateCohomology B (0 + q)
        = tateCohomology B q by rw [zero_add])
      = 𝟙 (tateCohomology B q) := by
  -- The key statement, proved for every degree and every module simultaneously:
  -- `tateLeftUnitorHom B r = eqToHom (Ĥ B r = Ĥ B (0 + r))`.
  suffices key : ∀ (r : ℤ) (B : Rep k G),
      tateLeftUnitorHom (k := k) (G := G) B r
        = eqToHom (congrArg (tateCohomology B) (show r = 0 + r by ring)) by
    have hkey := key q B
    rw [tateLeftUnitorHom] at hkey
    rw [reassoc_of% hkey]
    simp
  -- A pure `eqToHom`/`TateCohomology.δ` degree-bookkeeping identity, valid for any short
  -- exact sequence, obtained by collapsing `0 + r` to `r`.
  have hshift : ∀ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (r : ℤ),
      eqToHom (congrArg (tateCohomology S.X₃) (show r = 0 + r by ring)) ≫
          TateCohomology.δ hS (0 + r) ≫
          eqToHom (show tateCohomology S.X₁ ((0 + r) + 1)
            = tateCohomology S.X₁ (0 + (r + 1)) by
              rw [show ((0 + r) + 1 : ℤ) = 0 + (r + 1) by ring])
        = TateCohomology.δ hS r ≫
          eqToHom (congrArg (tateCohomology S.X₁)
            (show r + 1 = 0 + (r + 1) by ring)) := by
    intro S hS r
    rw [← Category.assoc, tateδ_eqToHom hS (show r = 0 + r by ring), Category.assoc,
      eqToHom_trans]
  intro r
  induction r using Int.induction_on with
  | zero =>
    intro B
    have hz0 := tateCup_left_unitor_zero (k := k) (G := G) B
    rw [tateLeftUnitorHom, ← cancel_mono (eqToHom (show
      tateCohomology B (0 + 0)
        = tateCohomology B 0 by rw [zero_add]))]
    simp only [eqToHom_refl, Category.comp_id]
    exact hz0
  | succ i ih =>
    intro B
    set S := TateCohomology.shiftUpShortComplex B with hSdef
    have hS : S.ShortExact := TateCohomology.shiftUpShortComplex_shortExact B
    have hac : ∀ n, IsZero (tateCohomology S.X₂ n) := fun n =>
      TateCohomology.isZero_tateCohomology_ind_full B n
    have : IsIso (TateCohomology.δ hS (i : ℤ)) :=
      isIso_tateδ_of_acyclic_middle hS hac (i : ℤ)
    have hstep := tateCup_left_unitor_delta_step hS (i : ℤ)
    rw [ih S.X₃, hshift hS (i : ℤ)] at hstep
    exact (cancel_epi (TateCohomology.δ hS (i : ℤ))).1 hstep
  | pred i ih =>
    intro B
    set S := TateCohomology.shiftDownShortComplex B with hSdef
    have hS : S.ShortExact := TateCohomology.shiftDownShortComplex_shortExact B
    have hac : ∀ n, IsZero (tateCohomology S.X₂ n) := fun n =>
      TateCohomology.isZero_tateCohomology_ind_full B n
    have : IsIso (TateCohomology.δ hS (0 + (-(i : ℤ) - 1))) :=
      isIso_tateδ_of_acyclic_middle hS hac (0 + (-(i : ℤ) - 1))
    -- `ih` at `S.X₁`, transported to the un-simplified degree `(-i-1)+1`.
    have ihX : tateLeftUnitorHom S.X₁ ((-(i : ℤ) - 1) + 1)
        = eqToHom (congrArg (tateCohomology S.X₁)
            (show ((-(i : ℤ) - 1) + 1) = 0 + ((-(i : ℤ) - 1) + 1) by ring)) := by
      have gen : ∀ (m : ℤ), m = -(i : ℤ) →
          tateLeftUnitorHom S.X₁ m
            = eqToHom (congrArg (tateCohomology S.X₁)
                (show m = 0 + m by ring)) := by
        rintro m rfl; exact ih S.X₁
      exact gen _ (by ring)
    have hstep := tateCup_left_unitor_delta_step hS (-(i : ℤ) - 1)
    rw [ihX, ← hshift hS (-(i : ℤ) - 1)] at hstep
    -- Cancel the (iso) `eqToHom` and `TateCohomology.δ` factors shared on the right.
    simp only [← Category.assoc] at hstep
    have hstep2 := (cancel_mono (eqToHom (show tateCohomology S.X₁
        ((0 + (-(i : ℤ) - 1)) + 1)
        = tateCohomology S.X₁ (0 + ((-(i : ℤ) - 1) + 1)) by
        rw [show ((0 + (-(i : ℤ) - 1)) + 1 : ℤ) = 0 + ((-(i : ℤ) - 1) + 1) by ring]))).1 hstep
    exact ((cancel_mono (TateCohomology.δ hS (0 + (-(i : ℤ) - 1)))).1 hstep2).symm

end groupCohomology
