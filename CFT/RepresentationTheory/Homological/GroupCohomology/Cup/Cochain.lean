/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Diagonal


/-!
# Cochain-level Tate cup product and the Leibniz rule (`cup:tate`)

blueprint.tex `\label{cup:tate}` proof (existence half): the cochain-level
product `(f, g) ↦ (f ⊗ g) ∘ φ` and the Leibniz rule derived from the diagonal
approximation's chain identity `eq:cup-diag-chain`.

Given a `DiagonalApprox k H` (from `cup-12-1`, packaging the diagonal maps
`φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q` with the chain identity and augmentation
normalisation) and a pairing `pairing : A ⊗ B ⟶ C` of `H`-modules, we define the
chain-level cup product on the `Hom`-complexes of the complete standard
resolution `X_• = TateCohomology.completeStandardComplex k H`:

  for `f : X_p ⟶ A` and `g : X_q ⟶ B`,
  `f · g := φ_{p,q} ≫ (f ⊗ g) ≫ pairing : X_{p+q} ⟶ C`.

A term `X_p ⟶ A` is exactly a degree-`p` element of the cochain complex
`Hom_H(X_•, A) = (X).linearYonedaObj k A` (whose degree-`p` object is
`ModuleCat.of k (X_p ⟶ A)`), and the coboundary `∂` of that complex is
precomposition with the resolution differential: `∂ f = (X).d (p+1) p ≫ f`.

## Main declarations

* `groupCohomology.cochainCup` — the chain-level product `f · g := φ_{p,q} ≫ (f ⊗ g) ≫
  pairing`, `k`-bilinear in `(f, g)` (`cochainCup_add_left`,
  `cochainCup_add_right`, `cochainCup_smul_left`, `cochainCup_smul_right`).
* `groupCohomology.cochainCup_leibniz` — the Leibniz rule
  `∂(f · g) = (∂ f) · g + (-1)^p f · (∂ g)`, i.e.
  `(X).d (p+q+1) (p+q) ≫ (f · g)
     = (∂f) · g + (-1)^p (f · ∂g)` (with the propositional-degree `eqToHom`
  reindexing carried over verbatim from `DiagonalApprox.chain`).  This is the
  only substantive computation of the existence half: it forces products of
  cocycles to be cocycles and makes the resulting class depend only on the
  classes of the factors.

## Reuse

`cup:tate` is a `build` node.  We consume the complete standard resolution and
its differential from `TateCohomology.CompleteStandardComplex`, the
`DiagonalApprox` structure from `groupCohomology.Diagonal`, and Mathlib's monoidal and
preadditive structure on `Rep k H`; nothing is redefined here.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable {k : Type u} [CommRing k] {H : Type u} [Group H]

open TateCohomology

local notation3 "X" => completeStandardComplex k H

variable {A B C : Rep k H}

/-- The chain-level Tate cup product induced by a diagonal approximation `D` and a
pairing `pairing : A ⊗ B ⟶ C`:

  `f · g := φ_{p,q} ≫ (f ⊗ g) ≫ pairing : X_{p+q} ⟶ C`,

for `f : X_p ⟶ A` and `g : X_q ⟶ B` (degree-`p` and degree-`q` elements of the
cochain complexes `Hom_H(X_•, A)`, `Hom_H(X_•, B)`).

blueprint.tex `cup:tate` (proof, existence: `(f, g) ↦ (f ⊗ g) φ`). -/
@[implicit_reducible]
noncomputable def cochainCup (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (f : (X).X p ⟶ A) (g : (X).X q ⟶ B) : (X).X (p + q) ⟶ C :=
  D.φ p q ≫ MonoidalCategory.tensorHom f g ≫ pairing

@[simp]
theorem cochainCup_def (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (f : (X).X p ⟶ A) (g : (X).X q ⟶ B) :
    cochainCup D pairing p q f g
      = D.φ p q ≫ MonoidalCategory.tensorHom f g ≫ pairing := rfl

/-- Additivity of the chain-level cup product in the left argument. -/
theorem cochainCup_add_left (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (f₁ f₂ : (X).X p ⟶ A) (g : (X).X q ⟶ B) :
    cochainCup D pairing p q (f₁ + f₂) g
      = cochainCup D pairing p q f₁ g + cochainCup D pairing p q f₂ g := by
  simp [cochainCup, MonoidalCategory.tensorHom_def,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add]

/-- Additivity of the chain-level cup product in the right argument. -/
theorem cochainCup_add_right (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (f : (X).X p ⟶ A) (g₁ g₂ : (X).X q ⟶ B) :
    cochainCup D pairing p q f (g₁ + g₂)
      = cochainCup D pairing p q f g₁ + cochainCup D pairing p q f g₂ := by
  simp [cochainCup, MonoidalCategory.tensorHom_def,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- `k`-linearity of the chain-level cup product in the left argument. -/
theorem cochainCup_smul_left (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (r : k) (f : (X).X p ⟶ A) (g : (X).X q ⟶ B) :
    cochainCup D pairing p q (r • f) g = r • cochainCup D pairing p q f g := by
  simp [cochainCup, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]

/-- `k`-linearity of the chain-level cup product in the right argument. -/
theorem cochainCup_smul_right (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (r : k) (f : (X).X p ⟶ A) (g : (X).X q ⟶ B) :
    cochainCup D pairing p q f (r • g) = r • cochainCup D pairing p q f g := by
  simp [cochainCup, MonoidalCategory.tensorHom_def,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]

/-- **Leibniz rule** for the chain-level Tate cup product (`cup:tate`, existence).

Writing `∂` for the coboundary of the `Hom`-complexes (precomposition with the
resolution differential, `∂ f = (X).d (p+1) p ≫ f`), the chain identity
`eq:cup-diag-chain` (`DiagonalApprox.chain`) yields

  `∂(f · g) = (∂ f) · g + (-1)^p (f · ∂ g)`.

Concretely, with the propositional-degree `eqToHom` reindexing carried over
verbatim from `DiagonalApprox.chain`:

  `(X).d (p+q+1) (p+q) ≫ (f · g)
     = eqToHom _ ≫ ((∂ f) · g) + (-1)^p • (eqToHom _ ≫ (f · ∂ g))`.

This is the load-bearing computation: it forces products of cocycles to be
cocycles and makes the resulting class depend only on the classes of the factors.

blueprint.tex `cup:tate` (proof, eq. `cup-diag-chain` ⇒ Leibniz). -/
theorem cochainCup_leibniz (D : DiagonalApprox k H) (pairing : A ⊗ B ⟶ C)
    (p q : ℤ) (f : (X).X p ⟶ A) (g : (X).X q ⟶ B) :
    (X).d (p + q + 1) (p + q) ≫ cochainCup D pairing p q f g
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
          cochainCup D pairing (p + 1) q ((X).d (p + 1) p ≫ f) g)
        + (Int.negOnePow p : ℤ) •
          (eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
            cochainCup D pairing p (q + 1) f ((X).d (q + 1) q ≫ g)) := by
  -- Unfold the products, regroup `∂ ≫ φ`, and substitute the chain identity.
  simp only [cochainCup_def]
  rw [← Category.assoc, D.chain p q, Preadditive.add_comp, Linear.smul_comp]
  -- Match the two summands with their `eqToHom`-reindexed cup products.
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · -- `(∂ ⊗ 1) ≫ (f ⊗ g) = (∂ ≫ f) ⊗ (1 ≫ g) = (∂ ≫ f) ⊗ g`.
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  · -- `(1 ⊗ ∂) ≫ (f ⊗ g) = (1 ≫ f) ⊗ (∂ ≫ g) = f ⊗ (∂ ≫ g)`.
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp]

/-- **Left-slot pairing naturality** for the chain-level cup: precomposing the
left factor with a `Rep`-morphism `ψ` is the same as absorbing `ψ ⊗ 𝟙` into the
pairing.  Pure `tensorHom` functoriality; no new input. -/
theorem cochainCup_comp_left (D : DiagonalApprox k H) {A A' B C : Rep k H}
    (pairing : A' ⊗ B ⟶ C) (p q : ℤ) (u : (X).X p ⟶ A) (ψ : A ⟶ A')
    (g : (X).X q ⟶ B) :
    cochainCup D pairing p q (u ≫ ψ) g
      = cochainCup D (MonoidalCategory.tensorHom ψ (𝟙 B) ≫ pairing) p q u g := by
  simp only [cochainCup_def]
  rw [show MonoidalCategory.tensorHom (u ≫ ψ) g
        = MonoidalCategory.tensorHom u g ≫ MonoidalCategory.tensorHom ψ (𝟙 B) by
        conv_lhs => rw [← Category.comp_id g]
        rw [MonoidalCategory.tensorHom_comp_tensorHom]]
  simp only [Category.assoc]

/-- **Right-slot pairing naturality** for the chain-level cup: precomposing the
right factor with a `Rep`-morphism `ψ` is the same as absorbing `𝟙 ⊗ ψ` into the
pairing.  Pure `tensorHom` functoriality; no new input. -/
theorem cochainCup_comp_right (D : DiagonalApprox k H) {A B B' C : Rep k H}
    (pairing : A ⊗ B' ⟶ C) (p q : ℤ) (u : (X).X p ⟶ A) (g : (X).X q ⟶ B)
    (ψ : B ⟶ B') :
    cochainCup D pairing p q u (g ≫ ψ)
      = cochainCup D (MonoidalCategory.tensorHom (𝟙 A) ψ ≫ pairing) p q u g := by
  simp only [cochainCup_def]
  rw [show MonoidalCategory.tensorHom u (g ≫ ψ)
        = MonoidalCategory.tensorHom u g ≫ MonoidalCategory.tensorHom (𝟙 A) ψ by
        conv_lhs => rw [← Category.comp_id u]
        rw [MonoidalCategory.tensorHom_comp_tensorHom]]
  simp only [Category.assoc]

/-- **Target-slot pairing naturality** for the chain-level cup: post-composing the
pairing with a `Rep`-morphism `ψ : C ⟶ C'` is the same as post-composing the whole
cup with `ψ`.  Pure associativity; no new input. -/
theorem cochainCup_comp_target (D : DiagonalApprox k H) {A B C C' : Rep k H}
    (pairing : A ⊗ B ⟶ C) (ψ : C ⟶ C') (p q : ℤ) (u : (X).X p ⟶ A)
    (g : (X).X q ⟶ B) :
    cochainCup D (pairing ≫ ψ) p q u g
      = cochainCup D pairing p q u g ≫ ψ := by
  simp only [cochainCup_def, Category.assoc]

/-- **Chain-level Leibniz–coboundary core** (`cup:delta-both`(a), HEART block,
transcribed to the complete standard resolution `X_• = completeStandardComplex`).

Given pairings `φ : A₂ ⊗ B₂ ⟶ C`, `φ_left : A₃ ⊗ B₁ ⟶ C`, `φ_right : A₁ ⊗ B₃ ⟶ C`
satisfying the two compatibility squares `hleft`/`hright` (the `hann`
annihilation square is *not* needed here — mirroring the reference
`groupCohomology.cupH_delta_both`), and cochain data
* `a_lift : X_p ⟶ A₂`, `a_conn : X_{p+1} ⟶ A₁`, `a'' : X_p ⟶ A₃` with
  `a_lift ≫ gA = a''` and `a_conn ≫ fA = ∂a_lift`,
* `b_lift : X_q ⟶ B₂`, `b_conn : X_{q+1} ⟶ B₁`, `b'' : X_q ⟶ B₃` with
  `b_lift ≫ gB = b''` and `b_conn ≫ fB = ∂b_lift`,

the signed sum of the two connecting-representative cochain cups is the
coboundary `∂(cochainCup D φ p q a_lift b_lift)`.  This is the genuine
mathematical content of `cup:delta-both`(a); the descent/comparison-bridge
assembly (`cup-14-1-1-2-2`) turns it into the cohomology-class vanishing.

The sign is kept as `Int.negOnePow p` (exactly as produced by
`cochainCup_leibniz`); reconciliation with `(-1 : k) ^ p.natAbs` and the
degree `eqToHom` bookkeeping of `tateCupOfDiagonal_delta_both` is done by the
assembly. -/
-- blueprint.tex cup:delta-both (Prop. 2.20)(a), chain-level HEART for the standard resolution
theorem cochainCup_delta_both_heart (D : DiagonalApprox k H)
    {A₁ A₂ A₃ B₁ B₂ B₃ C : Rep k H}
    (fA : A₁ ⟶ A₂) (gA : A₂ ⟶ A₃) (fB : B₁ ⟶ B₂) (gB : B₂ ⟶ B₃)
    (φ : A₂ ⊗ B₂ ⟶ C) (φ_left : A₃ ⊗ B₁ ⟶ C) (φ_right : A₁ ⊗ B₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 A₂) fB ≫ φ
      = MonoidalCategory.tensorHom gA (𝟙 B₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom fA (𝟙 B₂) ≫ φ
      = MonoidalCategory.tensorHom (𝟙 A₁) gB ≫ φ_right)
    (p q : ℤ)
    (a_lift : (X).X p ⟶ A₂) (a_conn : (X).X (p + 1) ⟶ A₁) (a'' : (X).X p ⟶ A₃)
    (b_lift : (X).X q ⟶ B₂) (b_conn : (X).X (q + 1) ⟶ B₁) (b'' : (X).X q ⟶ B₃)
    (hga : a_lift ≫ gA = a'') (hfa : a_conn ≫ fA = (X).d (p + 1) p ≫ a_lift)
    (hgb : b_lift ≫ gB = b'') (hfb : b_conn ≫ fB = (X).d (q + 1) q ≫ b_lift) :
    (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
        cochainCup D φ_right (p + 1) q a_conn b'')
      + (Int.negOnePow p : ℤ) •
        (eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
          cochainCup D φ_left p (q + 1) a'' b_conn)
      = (X).d (p + q + 1) (p + q) ≫ cochainCup D φ p q a_lift b_lift := by
  rw [cochainCup_leibniz]
  congr 1
  · congr 1
    rw [← hfa, cochainCup_comp_left, hright, ← cochainCup_comp_right, hgb]
  · congr 1
    congr 1
    rw [← hfb, cochainCup_comp_right, hleft, ← cochainCup_comp_left, hga]

/-- **Chain-level first-variable δ-Leibniz core, delta-LEFT (SES-valued) shape**
(`cup:delta`(i), chain-level HEART over the complete standard resolution
`X_• = completeStandardComplex k H`, `H` finite).

This is the chain-level transcription of `groupCohomology.cupH_delta_left`
(`CFT/Cup/Cohomology.lean`), and the *correct* engine for the first-variable
connecting-map compatibility (clause (iv) of `prop:profinite-cup-compat`,
`profiniteCup_compat_delta_fst_fg`).  Unlike `cochainCup_delta_both_heart` (whose
three pairings land in a single object `C`), here the pairings are **SES-valued**:
they go into a second short-complex-shaped sequence `C₁ →(fC) C₂ →(gC) C₃`, and the
target-side connecting map `fC` appears on the right-hand side — exactly what the
both-heart cannot express (see `profinite-cup-8-5-1-4`).

Given
* coefficient data `A₁ →(fA) A₂ →(gA) A₃` and `C₁ →(fC) C₂ →(gC) C₃`,
* pairings `φ : A₂ ⊗ B ⟶ C₂`, `φ' : A₁ ⊗ B ⟶ C₁`, `φ'' : A₃ ⊗ B ⟶ C₃` with the
  SES-valued compatibility squares
  `hφ' : (fA ⊗ 𝟙 B) ≫ φ = φ' ≫ fC` and `hφ'' : φ ≫ gC = (gA ⊗ 𝟙 B) ≫ φ''`
  (`φ''` is not needed for this identity, but is part of the SES pairing datum),
* negative-side connecting-representative cochain data `a_lift : X_p ⟶ A₂`,
  `a_conn : X_{p+1} ⟶ A₁`, `a'' : X_p ⟶ A₃` with `hga : a_lift ≫ gA = a''` and
  `hfa : a_conn ≫ fA = ∂ a_lift`,
* a cocycle `b : X_q ⟶ B` (`hb : ∂ b = 0`),

the coboundary of the middle-level lift `a_lift ∪_φ b` equals `fC` applied to the
cup of the δ-connecting representative `a_conn` with `b`:

  `∂(cochainCup D φ p q a_lift b)`
    `= eqToHom _ ≫ (cochainCup D φ' (p+1) q a_conn b ≫ fC)`.

This is precisely the defining relation of the δ_SC-connecting representative of
`(δ_neg a'') ∪_φ' b`, i.e. the chain-level identity `δ_SC(a'' ∪ b) = (δ_SA a'') ∪ b`
with the target degree bookkeeping `(p+q+1) = (p+1)+q` (blueprint degree
`(i-1)+m → i+m`).  The sign is carried by `cochainCup_leibniz`; since `b` is a
cocycle the second Leibniz summand vanishes and no sign survives (matching the
first-variable `cup:delta`(i), which has no `(-1)^p`). -/
-- blueprint.tex cup:delta (i), chain-level delta-LEFT HEART for the standard resolution
theorem cochainCup_delta_left_heart (D : DiagonalApprox k H)
    {A₁ A₂ A₃ B C₁ C₂ C₃ : Rep k H}
    (fA : A₁ ⟶ A₂) (gA : A₂ ⟶ A₃) (fC : C₁ ⟶ C₂) (gC : C₂ ⟶ C₃)
    (φ : A₂ ⊗ B ⟶ C₂) (φ' : A₁ ⊗ B ⟶ C₁) (φ'' : A₃ ⊗ B ⟶ C₃)
    (hφ' : MonoidalCategory.tensorHom fA (𝟙 B) ≫ φ = φ' ≫ fC)
    (hφ'' : φ ≫ gC = MonoidalCategory.tensorHom gA (𝟙 B) ≫ φ'')
    (p q : ℤ)
    (a_lift : (X).X p ⟶ A₂) (a_conn : (X).X (p + 1) ⟶ A₁) (a'' : (X).X p ⟶ A₃)
    (b : (X).X q ⟶ B)
    (hga : a_lift ≫ gA = a'') (hfa : a_conn ≫ fA = (X).d (p + 1) p ≫ a_lift)
    (hb : (X).d (q + 1) q ≫ b = 0) :
    (X).d (p + q + 1) (p + q) ≫ cochainCup D φ p q a_lift b
      = eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
          (cochainCup D φ' (p + 1) q a_conn b ≫ fC) := by
  -- `hga`, `hφ''` belong to the consumer-facing statement (port-source); this proof does not
  -- need them.
  have _ := hga
  have _ := hφ''
  rw [cochainCup_leibniz]
  -- The second Leibniz summand vanishes because `b` is a cocycle.
  have hz : cochainCup D φ p (q + 1) a_lift ((X).d (q + 1) q ≫ b) = 0 := by
    rw [hb]
    simp [cochainCup, MonoidalCategory.tensorHom_def]
  rw [hz, CategoryTheory.Limits.comp_zero, smul_zero, add_zero]
  -- The first summand is the connecting-representative relation.
  rw [← hfa, cochainCup_comp_left, hφ', cochainCup_comp_target]

end groupCohomology
