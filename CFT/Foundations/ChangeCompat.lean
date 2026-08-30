/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
import CFT.Foundations.ChangeOfGroup
import CFT.Foundations.Corestriction
import CFT.Foundations.CorestrictionHomotopy
import CFT.Foundations.LongExactSequence
import CFT.Foundations.DimensionShift
import CFT.Foundations.DoubleCoset
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Coinduced

/-!
# Foundations: compatibilities of the change-of-group maps

This module records the compatibilities of the change-of-group maps `res`, `inf`
and `conj` (`σ_*`) of `CFT/Foundations/ChangeOfGroup.lean` from the blueprint
proposition `foundations:change-compat` (blueprint.tex line 1023).

This is the corestriction-**free** portion. The clauses involving `cor` (its
naturality, its compatibility with the connecting map `δ`, clause (4)
`inf∘cor=cor∘inf`, and the `cor` part of clause (5)) are developed separately in
`foundations-9-1-4`, once the corestriction map `CFT.Foundations.cor` lands
(`foundations-8-3-2`). The `δ`-compatibility clauses (1)/(2) for `res` and `inf`
live in `foundations-9-1-2` / `foundations-9-1-3`.

## Contents

* Naturality in `A` of `res`, `inf` and `conj`: a morphism `φ : A ⟶ A'` of
  `G`-modules induces commuting squares with each change-of-group map. These are
  immediate from bifunctoriality of `groupCohomology.map` (`map_comp`).
  -- blueprint.tex foundations:change-compat (Prop. 1.20)

The algebraic compatibilities (clause (3) `inf∘res=res∘inf` and clause (5)
`σ_*` commutes with `inf`,`res`) are handled in the dedicated proof children
`foundations-9-1-1-1` and `foundations-9-1-1-2`; they require the coefficient
identifications between the various nested invariants/restrictions, analogous to
`infTransCoeffIso`.

## Reuse

All maps (`res`, `inf`, `conj`) are reused from `CFT/Foundations/ChangeOfGroup.lean`, and the
congruence bookkeeping is Mathlib's `groupCohomology.map_congr`; nothing is redefined here.
-/

open CategoryTheory Rep Representation

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## Naturality in the coefficient module (`foundations:change-compat`) -/

/-- **Naturality of restriction in `A`.** A morphism `φ : A ⟶ A'` of `G`-modules
induces a commuting square with `res^G_H`: restricting after applying `φ` equals
applying `φ` (on `H`-cohomology) after restricting.

Both composites unfold, via bifunctoriality of `groupCohomology.map`, to the map
induced by the pair `(H ↪ G, φ|_H)`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of res in A
theorem res_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ res A' H n =
      res A H n ≫
        groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n := by
  rw [res, res, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (by ext x; rfl) (by ext x; rfl) n

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of inflation in `A`.** A morphism `φ : A ⟶ A'` of `G`-modules
induces a commuting square with `inf^{G/H}_G`, where the coefficient side uses the
functor `quotientToInvariantsFunctor H : Rep k G ⥤ Rep k (G/H)` sending `φ` to the
induced map `A^H ⟶ A'^H`.

Both composites unfold to the map induced by the pair `(G ↠ G/H, φ|_{A^H} ↪ φ)`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of inf in A
theorem inf_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) [H.Normal]
    (n : ℕ) :
    groupCohomology.map (MonoidHom.id (G ⧸ H))
        ((Rep.quotientToInvariantsFunctor (k := k) H).map φ) n ≫ inf A' H n =
      inf A H n ≫ groupCohomology.map (MonoidHom.id G) φ n := by
  rw [inf, inf, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (by ext x; rfl) (by ext x; rfl) n

/-- **Naturality of conjugation in `A`.** A morphism `φ : A ⟶ A'` of `G`-modules
induces a commuting square with `σ_* : Hⁿ(H, A|_H) → Hⁿ(σHσ⁻¹, A|_{σHσ⁻¹})`.

The two composite coefficient maps are `A'.ρ σ ∘ φ` and `φ ∘ A.ρ σ`, which agree
because `φ` is `G`-equivariant (`hom_comm_apply φ σ`). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of σ_* in A
theorem conj_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G) (σ : G)
    (n : ℕ) :
    groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n ≫
        conj A' H σ n =
      conj A H σ n ≫
        groupCohomology.map (MonoidHom.id (conjSubgroup H σ))
          ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ) n := by
  rw [conj, conj, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (by ext x; rfl) ?_ n
  ext x
  exact (hom_comm_apply φ σ x).symm

/-! ## Inflation and the connecting map `δ` (`foundations:change-compat`, clause (2))

Inflation commutes with the connecting homomorphism of a short exact sequence
`0 → A → B → C → 0` of `G`-modules **only under a side condition**: the sequence
of `H`-invariants `0 → Aᴴ → Bᴴ → Cᴴ → 0` must again be short exact. (Left-exactness
of `(-)^H` is automatic; the extra input is right-exactness, i.e. surjectivity of
`Bᴴ → Cᴴ`, equivalently the vanishing of the connecting map `Cᴴ → H¹(H, A)`.)

We carry this side condition **exactly** as the hypothesis that the image short
complex `X.map (quotientToInvariantsFunctor H)` is `ShortExact` — this is precisely
the existence of the `G/H`-side connecting map `δ_H` used in the statement, with
no strengthening to `H¹(H, A) = 0`. -/

/-- The `H`-invariants functor `Rep k G ⥤ Rep k (G/H)` preserves zero morphisms.
This is needed to form `X.map (quotientToInvariantsFunctor H)` (Mathlib registers
the analogous instance for `invariantsFunctor` but not for this quotient variant).
It holds because the functor's action on morphisms factors through
`resFunctor` and `invariantsFunctor`, both of which preserve zero. -/
instance quotientToInvariantsFunctor_preservesZeroMorphisms
    (H : Subgroup G) [H.Normal] :
    (Rep.quotientToInvariantsFunctor (k := k) H).PreservesZeroMorphisms where
  map_zero X Y := by
    apply Rep.hom_ext
    ext x
    rfl

/-- **Inflation commutes with the connecting map `δ` under `H`-invariants
exactness.** For a closed normal `H ◁ G` and a short exact sequence
`X : 0 → A → B → C → 0` of `G`-modules whose `H`-invariants short complex
`X.map (quotientToInvariantsFunctor H) : 0 → Aᴴ → Bᴴ → Cᴴ → 0` is again short
exact (hypothesis `hXH`), inflation intertwines the two connecting maps:
`inf^{G/H}_G ∘ δ_H = δ ∘ inf^{G/H}_G`.

Here `δ_H = groupCohomology.δ hXH` is the connecting map of the `G/H`-cohomology long exact
sequence of the `H`-invariants sequence, and `δ = groupCohomology.δ hX` is that of the
`G`-cohomology long exact sequence of `X`.

The side condition `hXH` is carried **exactly** (it is what makes `δ_H` exist);
it is *not* strengthened to `H¹(H, A) = 0`, which is only sufficient. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (2)
theorem inf_comm_δ {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (H : Subgroup G) [H.Normal]
    (hXH : (X.map (Rep.quotientToInvariantsFunctor (k := k) H)).ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ hXH i j hij ≫ inf X.X₁ H j = inf X.X₃ H i ≫ groupCohomology.δ hX i j hij := by
  -- The coefficient inclusion `Aᴴ ↪ A` (as a morphism `res (mk' H) (A^H) ⟶ A`),
  -- the same one underlying `inf` (see `ChangeOfGroup.inf`). The domain is written
  -- as `(X.map QTI).Xᵢ` (defeq to `X.Xᵢ.quotientToInvariants H`) so the components
  -- have exactly the types demanded by the mapped short complex.
  let coeff₁ : Rep.res (QuotientGroup.mk' H)
      ((X.map (Rep.quotientToInvariantsFunctor (k := k) H)).X₁) ⟶ X.X₁ :=
    ofHom (X.X₁.ρ.quotientToInvariants_lift H)
  let coeff₂ : Rep.res (QuotientGroup.mk' H)
      ((X.map (Rep.quotientToInvariantsFunctor (k := k) H)).X₂) ⟶ X.X₂ :=
    ofHom (X.X₂.ρ.quotientToInvariants_lift H)
  let coeff₃ : Rep.res (QuotientGroup.mk' H)
      ((X.map (Rep.quotientToInvariantsFunctor (k := k) H)).X₃) ⟶ X.X₃ :=
    ofHom (X.X₃.ρ.quotientToInvariants_lift H)
  -- The morphism of short exact sequences of cochain complexes induced by the
  -- compatible pair `(G ↠ G/H, Aᴴ ↪ A)`: on the `H`-invariants sequence over
  -- `G/H` to the original sequence over `G`. Each component is the change-of-group
  -- cochain map `cochainsMap (mk' H) (coeff -)`, and the two squares commute by
  -- functoriality of `cochainsMap` (`cochainsMap_comp`) together with naturality
  -- of the coefficient inclusion `Aᴴ ↪ A`.
  let Φ : (X.map (Rep.quotientToInvariantsFunctor (k := k) H)).map
            (groupCohomology.cochainsFunctor k (G ⧸ H)) ⟶
          X.map (groupCohomology.cochainsFunctor k G) :=
    { τ₁ := groupCohomology.cochainsMap (QuotientGroup.mk' H) coeff₁
      τ₂ := groupCohomology.cochainsMap (QuotientGroup.mk' H) coeff₂
      τ₃ := groupCohomology.cochainsMap (QuotientGroup.mk' H) coeff₃
      comm₁₂ := rfl
      comm₂₃ := rfl }
  -- Snake-lemma naturality of `δ` for this group-changing morphism of short
  -- exact sequences of cochain complexes.
  have hnat := HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupCohomology.map_cochainsFunctor_shortExact hXH)
    (groupCohomology.map_cochainsFunctor_shortExact hX) i j hij
  -- Identify the two `homologyMap`s with `inf`, and the two `δ`s with `groupCohomology.δ`;
  -- all identifications hold definitionally (`inf = homologyMap (cochainsMap …)`,
  -- `groupCohomology.δ = δ = (map_cochainsFunctor_shortExact …).δ`).
  exact hnat

/-! ## Compatibility with the connecting map `δ` (`foundations:change-compat`, (1))

Clause (1) of `foundations:change-compat`: for a closed subgroup `H ⊆ G` and a
short exact sequence `0 → A → B → C → 0` of `G`-modules, `res^G_H` and `σ_*`
commute with the connecting homomorphism `δ` **unconditionally**. Here `δ` on the
target side is the connecting map of the short exact sequence obtained by
restricting the modules to `H` (respectively to `σHσ⁻¹`).

As in the blueprint proof, this is *not* a consequence of Mathlib's
`groupCohomology.δ_naturality` (re-exported as `groupCohomology.δ_naturality`), which only
covers morphisms of short exact sequences over a **fixed** group
(`MonoidHom.id G`). Restriction and conjugation change the group, so these
clauses need the snake-lemma naturality of `δ` along the group-changing morphism
of short exact sequences of cochain complexes (`build`). -/

/-- Restriction preserves short exactness: restricting a short exact sequence of
`G`-modules to a subgroup `H` yields a short exact sequence of `H`-modules.

`Rep.resFunctor H.subtype` is exact — it is simultaneously a right adjoint (of
`ind`) and a left adjoint (of `coind`) — so it preserves short exact sequences.
This is the fact that the blueprint invokes ("`A ↦ C^•(G, A)` is exact") to
turn restriction into a map of short exact sequences of complexes. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — restriction is exact
theorem shortExact_map_resFunctor {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    (H : Subgroup G) : (X.map (Rep.resFunctor H.subtype)).ShortExact := by
  have := (Rep.indResAdjunction.{u} k H.subtype).rightAdjoint_preservesLimits.{u, u}
  have := (Rep.resCoindAdjunction.{u} k H.subtype).leftAdjoint_preservesColimits.{u, u}
  exact hX.map_of_exact (Rep.resFunctor.{u} (k := k) H.subtype)

/-- The morphism of short exact sequences of cochain complexes underlying
restriction: on each module it is `cochainsMap H.subtype (𝟙 _)`, the chain map
inducing `res` on cohomology. This exhibits `res` as a group-changing morphism of
short exact sequences of complexes, so that the snake-lemma naturality of `δ`
(`HomologicalComplex.HomologySequence.δ_naturality`) applies. -/
noncomputable def resCochainsMapShortComplexHom {X : ShortComplex (Rep.{u} k G)}
    (H : Subgroup G) :
    X.map (groupCohomology.cochainsFunctor k G) ⟶
      (X.map (Rep.resFunctor H.subtype)).map (groupCohomology.cochainsFunctor k H) where
  τ₁ := groupCohomology.cochainsMap H.subtype (𝟙 (Rep.res H.subtype X.X₁))
  τ₂ := groupCohomology.cochainsMap H.subtype (𝟙 (Rep.res H.subtype X.X₂))
  τ₃ := groupCohomology.cochainsMap H.subtype (𝟙 (Rep.res H.subtype X.X₃))
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext x
    rfl
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- **Restriction commutes with the connecting map `δ` (unconditional).** For a
subgroup `H ⊆ G` and a short exact sequence `0 → A → B → C → 0` of `G`-modules,
`res^G_H ∘ δ = δ ∘ res^G_H`, where the target `δ` is the connecting map of the
restricted short exact sequence of `H`-modules `0 → A|_H → B|_H → C|_H → 0`.

Unconditional: no exactness of an invariant sequence is required, because the
module is not changed. This is the group-changing snake-lemma naturality that
Mathlib's `δ_naturality` does not cover. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — res ∘ δ = δ ∘ res
theorem res_comm_δ {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact) (H : Subgroup G)
    (i j : ℕ) (hij : i + 1 = j) :
    res X.X₃ H i ≫ groupCohomology.δ (shortExact_map_resFunctor hX H) i j hij =
      groupCohomology.δ hX i j hij ≫ res X.X₁ H j :=
  -- `res = groupCohomology.map H.subtype (𝟙 _) = homologyMap (cochainsMap H.subtype (𝟙 _))`,
  -- and `res_...ShortComplexHom` is the underlying morphism of short exact sequences of
  -- cochain complexes; snake-lemma naturality of `δ` gives the square (up to symmetry).
  (HomologicalComplex.HomologySequence.δ_naturality
    (resCochainsMapShortComplexHom H)
    (groupCohomology.map_cochainsFunctor_shortExact hX)
    (groupCohomology.map_cochainsFunctor_shortExact (shortExact_map_resFunctor hX H)) i j hij).symm

/-- **Naturality of the conjugation coefficient morphism `conjCoeff` in the
module.** A morphism `ψ : A ⟶ A'` of `G`-modules commutes with the coefficient
maps `conjCoeff` (whose underlying map is `ρ σ`), because `ψ` is `G`-equivariant
(`hom_comm_apply ψ σ`). This is the `Rep`-level naturality that makes the vertical
cochain maps `cochainsMap (conjHom H σ) (conjCoeff · H σ)` assemble into a
morphism of short exact sequences of cochain complexes. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of conjCoeff in A
lemma conjCoeff_naturality {A A' : Rep k G} (ψ : A ⟶ A') (H : Subgroup G) (σ : G) :
    (Rep.resFunctor (conjHom H σ)).map ((Rep.resFunctor H.subtype).map ψ) ≫ conjCoeff A' H σ
      = conjCoeff A H σ ≫ (Rep.resFunctor (conjSubgroup H σ).subtype).map ψ := by
  ext x
  exact (hom_comm_apply ψ σ x).symm

/-- **Conjugation commutes with the connecting map `δ` (unconditional).** For a
subgroup `H ⊆ G`, an element `σ ∈ G` and a short exact sequence
`0 → A → B → C → 0` of `G`-modules, `σ_* ∘ δ = δ ∘ σ_*`, where the source `δ`
is the connecting map of the sequence restricted to `H` and the target `δ` is the
connecting map of the sequence restricted to `σHσ⁻¹`.

Unconditional: conjugation is induced by the fixed compatible pair
`(conjHom H σ, conjCoeff · H σ)` for a fixed module, so the group-changing
snake-lemma naturality of `δ` applies. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — σ_* ∘ δ = δ ∘ σ_*
theorem conj_comm_δ {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact) (H : Subgroup G)
    (σ : G) (i j : ℕ) (hij : i + 1 = j) :
    conj X.X₃ H σ i ≫ groupCohomology.δ (shortExact_map_resFunctor hX (conjSubgroup H σ)) i j hij =
      groupCohomology.δ (shortExact_map_resFunctor hX H) i j hij ≫ conj X.X₁ H σ j := by
  -- The morphism of short exact sequences of cochain complexes induced by
  -- conjugation: over `H` on the source, over `σHσ⁻¹` on the target, with each
  -- vertical map the cochain map `cochainsMap (conjHom H σ) (conjCoeff · H σ)`.
  let φ : (X.map (Rep.resFunctor H.subtype)).map (groupCohomology.cochainsFunctor k H) ⟶
      (X.map (Rep.resFunctor (conjSubgroup H σ).subtype)).map
        (groupCohomology.cochainsFunctor k (conjSubgroup H σ)) :=
    { τ₁ := groupCohomology.cochainsMap (conjHom H σ) (conjCoeff X.X₁ H σ)
      τ₂ := groupCohomology.cochainsMap (conjHom H σ) (conjCoeff X.X₂ H σ)
      τ₃ := groupCohomology.cochainsMap (conjHom H σ) (conjCoeff X.X₃ H σ)
      comm₁₂ := by
        exact congrArg (groupCohomology.cochainsMap (conjHom H σ))
          (conjCoeff_naturality X.f H σ) |>.symm
      comm₂₃ := by
        exact congrArg (groupCohomology.cochainsMap (conjHom H σ))
          (conjCoeff_naturality X.g H σ) |>.symm }
  -- Snake-lemma naturality of `δ` for this group-changing morphism of SES of
  -- cochain complexes (Mathlib's `δ_naturality` only covers `MonoidHom.id G`).
  have h := HomologicalComplex.HomologySequence.δ_naturality φ
    (groupCohomology.map_cochainsFunctor_shortExact (shortExact_map_resFunctor hX H))
    (groupCohomology.map_cochainsFunctor_shortExact
      (shortExact_map_resFunctor hX (conjSubgroup H σ)))
    i j hij
  exact h.symm

/-! ## Compatibility of conjugation with restriction (`foundations:change-compat` (5))

The corestriction-free part of clause (5): `σ_*` commutes with `res`. (The `inf`
part of clause (5) needs a conjugation map on *quotient*-group cohomology — the
subgroup-based `conj` cannot act on `Hⁿ(U/V, -)` — and is handled in the follow-up
`foundations-9-1-1-2-1`; the `cor` part lives in `foundations-9-1-4`.) -/

set_option backward.isDefEq.respectTransparency false in
/-- **Conjugation commutes with restriction** (blueprint clause (5)).
For subgroups `V ⊆ H ⊆ G` and `σ : G`, conjugation by `σ` sends the pair
`V ⊆ H` to `σVσ⁻¹ ⊆ σHσ⁻¹`, and the induced square

```
Hⁿ(H, A|_H)      --res-->  Hⁿ(V, A|_V)
   | σ_*                       | σ_*
Hⁿ(σHσ⁻¹, A|)    --res-->  Hⁿ(σVσ⁻¹, A|)
```

commutes. Both restrictions are `groupCohomology.map` along the subgroup
inclusions (the internal `res^H_V` of `foundations:res`), and the coefficient
identifications hold definitionally since `Rep.res` is functorial in the group
(`res (V ↪ H) (A|_H) = A|_V`). Visible on cochains (blueprint proof): both
composites are the map induced by the pair `(τ' ↦ σ⁻¹τ'σ : σVσ⁻¹ →* H, a ↦ σ·a)`,
so the identity closes by bifunctoriality of `groupCohomology.map`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — clause (5): σ_* commutes with res
theorem conj_res (A : Rep k G) {V H : Subgroup G} (hVH : V ≤ H) (σ : G) (n : ℕ) :
    conj A H σ n ≫
        groupCohomology.map (Subgroup.inclusion (Subgroup.map_mono hVH))
          (𝟙 (Rep.res (conjSubgroup V σ).subtype A)) n =
      groupCohomology.map (Subgroup.inclusion hVH)
          (𝟙 (Rep.res V.subtype A)) n ≫ conj A V σ n := by
  rw [conj, conj, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext τ'
    simp [Subgroup.coe_inclusion]
  · ext x; rfl

/-! ## `cor ∘ res = index` and `res ∘ cor = N_{G/H}` (`foundations:cor-res`)

Blueprint corollary `foundations:cor-res` (blueprint.tex line 845): for an open
subgroup `H ⊆ G`,

* `cor^H_G ∘ res^G_H = [G:H]` (multiplication by the index) on `Hⁿ(G, A)`; and
* if `H ◁ G` then `res^G_H ∘ cor^H_G = N_{G/H}` on `Hⁿ(H, A)`, the norm/trace
  over `G/H` acting through the conjugation maps `σ_*`.

The first is the specialization to `V = U = H` of the double-coset formula
(`foundations:double-coset`), or directly: in degree `0` it is
`N_{G/H} ∘ (Aᴳ ↪ Aᴴ) = [G:H]` and dimension shifting propagates it. The second
is the double-coset formula specialized to `V = U = H` normal. -/

section CorRes

variable (A : Rep k G) (H : Subgroup G) [Fintype (G ⧸ H)]

omit [Fintype (G ⧸ H)] in
/-- For a normal subgroup `H ◁ G`, conjugation `σ_*` maps `Hⁿ(H, A)` to itself:
`conjSubgroup H σ = H.map (MulAut.conj σ) = H`. This lets the norm `N_{G/H}`
(the sum of the `σ_*` over the finite quotient `G/H`) be an endomorphism of
`Hⁿ(H, A)`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21); foundations:conj (Prop. 1.18)
theorem conjSubgroup_of_normal [H.Normal] (σ : G) : conjSubgroup H σ = H := by
  ext x
  simp only [conjSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply] using ‹H.Normal›.conj_mem h hh σ
  · intro hx
    refine ⟨σ⁻¹ * x * σ, ?_, ?_⟩
    · simpa using ‹H.Normal›.conj_mem x hx σ⁻¹
    · change (MulAut.conj σ) (σ⁻¹ * x * σ) = x
      rw [MulAut.conj_apply]; group

/-- **The norm `N_{G/H} : Hⁿ(H, A) → Hⁿ(H, A)`** for a normal open subgroup
`H ◁ G`: the trace over the finite quotient `G/H` of the conjugation maps `σ_*`.
Since `H` acts trivially on `Hⁿ(H, A)` (`foundations:conj`), each `σ_*` depends
only on the coset `σH`, so summing over coset representatives `g.out` is
well-defined and yields the `G/H`-norm the blueprint calls `N_{G/H}`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — norm N_{G/H} via σ_*
noncomputable def quotNorm [H.Normal] (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology (Rep.res H.subtype A) n :=
  ∑ g : G ⧸ H,
    conj A H g.out n ≫
      eqToHom (congrArg (fun K : Subgroup G => groupCohomology (Rep.res K.subtype A) n)
        (conjSubgroup_of_normal H g.out))

/-- The **degree-0 restriction on invariants** `Aᴳ ↪ Aᴴ`: a `G`-invariant of `A`
is in particular `H`-invariant, so the inclusion of the underlying vector gives a
`k`-linear map `A.ρ.invariants →ₗ[k] (Rep.res H.subtype A).ρ.invariants`. This is
the degree-0 value of `res A H 0` transported through `groupCohomology.H0Iso`. -/
-- blueprint.tex foundations:res (Def. 1.14) — degree-0 restriction is `Aᴳ ↪ Aᴴ`
noncomputable def resInv :
    A.ρ.invariants →ₗ[k] (Rep.res H.subtype A).ρ.invariants where
  toFun a := ⟨(a : A), fun h => a.2 (H.subtype h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The **degree-0 norm of a `G`-invariant** is `[G:H]` times itself. For
`a ∈ Aᴳ`, each summand `A.ρ (corRep H q)⁻¹ a = a` (by `G`-invariance), and there
are `[G:H]` right cosets, so `N_{G/H}(a) = |H\G| • a = [G:H] • a`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — N_{G/H} of a G-invariant is [G:H]•a
theorem corNormRaw_apply_of_invariants (a : A.ρ.invariants) :
    corNormRaw A H (a : A) = (H.index) • (a : A) := by
  rw [corNormRaw, LinearMap.sum_apply]
  have hinv : ∀ g : G, A.ρ g (a : A) = (a : A) := fun g => a.2 g
  rw [Finset.sum_congr rfl (fun q _ => hinv (corRep H q)⁻¹), Finset.sum_const]
  congr 1
  rw [Finset.card_univ, H.index_eq_card, Nat.card_eq_fintype_card,
    QuotientGroup.card_quotient_rightRel]

/-- The composite `N_{G/H} ∘ (Aᴳ ↪ Aᴴ)` is multiplication by `[G:H]` on `Aᴳ`
(degree-0 base case of blueprint `foundations:cor-res`, first identity). -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — corNorm ∘ resInv = [G:H] on Aᴳ
theorem corNorm_comp_resInv :
    corNorm A H ∘ₗ resInv A H = (H.index) • LinearMap.id := by
  refine LinearMap.ext fun a => Subtype.ext ?_
  change corNormRaw A H (a : A) = _
  rw [corNormRaw_apply_of_invariants]
  rfl

omit [Fintype (G ⧸ H)] in
/-- **Degree-0 restriction transported through `H0Iso` is `Aᴳ ↪ Aᴴ`.** The
composite `res A H 0 ≫ (H0Iso Aᴴ).hom` equals `(H0Iso Aᴳ).hom ≫ (Aᴳ ↪ Aᴴ)`,
identifying `res` in degree 0 with the inclusion `resInv` of invariants. -/
-- blueprint.tex foundations:res (Def. 1.14) — res A H 0 through H0Iso is resInv
theorem res_zero_H0Iso :
    res A H 0 ≫ (groupCohomology.H0Iso (Rep.res H.subtype A)).hom
      = (groupCohomology.H0Iso A).hom ≫ ModuleCat.ofHom (resInv A H) := by
  have hmono : Mono (ModuleCat.ofHom (Rep.res H.subtype A).ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  -- `map_H0Iso_hom_f`, with `(shortComplexH0 _).f` unfolded to the plain inclusion
  -- `Aᴳ ↪ A` (avoids the `(shortComplexH0 _).X₁` retyping that blocks reassociation).
  have hmap : res A H 0 ≫ (groupCohomology.H0Iso (Rep.res H.subtype A)).hom
        ≫ ModuleCat.ofHom (Rep.res H.subtype A).ρ.invariants.subtype
      = (groupCohomology.H0Iso A).hom ≫ ModuleCat.ofHom A.ρ.invariants.subtype := by
    have h := groupCohomology.map_H0Iso_hom_f (f := H.subtype)
      (φ := 𝟙 (Rep.res H.subtype A))
    rw [groupCohomology.shortComplexH0_f, groupCohomology.shortComplexH0_f] at h
    exact h
  refine (cancel_mono (ModuleCat.ofHom (Rep.res H.subtype A).ρ.invariants.subtype)).1 ?_
  rw [Category.assoc, Category.assoc, hmap]
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- **`cor^H_G ∘ res^G_H = [G:H]` on `H⁰(G, A)`** (degree-0 base case of
blueprint `foundations:cor-res`, first identity). On `H⁰(G, A)`, corestriction
after restriction is `N_{G/H} ∘ (Aᴳ ↪ Aᴴ)`, i.e. multiplication by the index
`[G:H]`. This is the base case propagated to all degrees by dimension shifting in
`foundations-9-3-1-3`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — cor∘res = [G:H] in degree 0
theorem res_comp_cor_zero :
    res A H 0 ≫ cor A H 0 = (H.index) • 𝟙 (groupCohomology A 0) := by
  set B := Rep.res H.subtype A with hB
  -- `res` in degree 0, solved for `res` from `res_zero_H0Iso`.
  have hres : res A H 0
      = (groupCohomology.H0Iso A).hom ≫ ModuleCat.ofHom (resInv A H)
          ≫ (groupCohomology.H0Iso B).inv := by
    rw [← Category.assoc, ← res_zero_H0Iso A H, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- `cor` in degree 0, solved for `cor` from `cor_zero`.
  have hcor : cor A H 0
      = (groupCohomology.H0Iso B).hom ≫ ModuleCat.ofHom (corNorm A H)
          ≫ (groupCohomology.H0Iso A).inv := by
    rw [← cor_zero A H]
    simp
  rw [hres, hcor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom (resInv A H)), ← ModuleCat.ofHom_comp,
    corNorm_comp_resInv]
  -- `ofHom (n • id) = n • 𝟙`, then conjugation by the iso is the identity.
  rw [show ModuleCat.ofHom ((H.index) • LinearMap.id :
        A.ρ.invariants →ₗ[k] A.ρ.invariants)
      = (H.index) • 𝟙 (ModuleCat.of k A.ρ.invariants) by
        apply ModuleCat.hom_ext; ext x; simp]
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
    Iso.hom_inv_id]

/-- Corestriction is natural in the subgroup up to the corresponding `eqToHom`:
for equal subgroups `S = S'`, `cor` over `S` is the transport of `cor` over `S'`.
(Both `Fintype` instances agree since `Fintype` is a subsingleton.) -/
-- blueprint.tex foundations:cor — cor is natural in the subgroup
theorem cor_congr_subgroup {W : Type u} [Group W] (C : Rep k W) {S S' : Subgroup W}
    (h : S = S') [Fintype (W ⧸ S)] [Fintype (W ⧸ S')] (n : ℕ) :
    cor C S n
      = eqToHom (show groupCohomology (Rep.res S.subtype C) n
          = groupCohomology (Rep.res S'.subtype C) n by rw [h]) ≫ cor C S' n := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  congr 1
  exact Subsingleton.elim _ _

-- large cross-shape defeq over the three-factor transport splice; measured >200000
/-- The change-of-group map along `MulEquiv.subgroupCongr` (for equal subgroups
`S = S'`) with the canonical coefficient identification is the corresponding
`eqToHom`. This is the `subgroupCongr` analogue of `map_inclusion_eqToHom`. -/
-- blueprint.tex foundations:cor — the subgroup-equality transport as a change-of-group map
theorem map_subgroupCongr_eqToHom {W : Type u} [Group W] (C : Rep k W)
    {S S' : Subgroup W} (h : S = S') (n : ℕ) :
    groupCohomology.map (MulEquiv.subgroupCongr h).symm.toMonoidHom
        (eqToHom (congrArg (fun φ => Rep.res φ C)
          (show S.subtype.comp (MulEquiv.subgroupCongr h).symm.toMonoidHom = S'.subtype by
            ext x; simp))) n
      = eqToHom (show groupCohomology (Rep.res S.subtype C) n
          = groupCohomology (Rep.res S'.subtype C) n by rw [h]) := by
  subst h
  have hid : (eqToHom (congrArg (fun φ => Rep.res φ C)
      (show S.subtype.comp (MulEquiv.subgroupCongr (rfl : S = S)).symm.toMonoidHom = S.subtype by
        ext x; simp))) = 𝟙 (Rep.res S.subtype C) := by
    apply Rep.hom_ext; ext x; rfl
  -- quantify over the proof so `simp` matches whatever proof term the goal carries
  have hmh : ∀ hp : S = S, (MulEquiv.subgroupCongr hp).symm.toMonoidHom = MonoidHom.id ↥S := by
    intro hp; ext x; rfl
  simp only [hid, eqToHom_refl]
  convert groupCohomology.map_id (B := Rep.res S.subtype C) n using 2
  ext x; rfl

/-- **Per-term specialization of the double-coset formula for `U = V = H`
normal.** For a normal open subgroup `H ◁ G` and `σ : G`, the double-coset
summand `dcTerm H H A σ n` collapses to the single conjugation map `σ_*`
(retyped from `Hⁿ(σHσ⁻¹, A)` back to `Hⁿ(H, A)` via `conjSubgroup_of_normal`).

Indeed, for `H` normal `Kσ = H ∩ σ⁻¹Hσ = H` and `Lσ = H ∩ σHσ⁻¹ = H`, so the
restriction factor `res^H_{Kσ}` and the corestriction factor `cor^{Lσ}_H` are
both identities, leaving only `σ_*`. This is precisely the summand of `quotNorm`,
so summing over the double cosets `H\G/H ≃ G/H` (`foundations-9-3-2-2`) yields
`res∘cor = N_{G/H}`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21); foundations:double-coset — dcTerm for U=V=H normal
theorem dcTerm_self_normal [H.Normal] (σ : G) (n : ℕ) :
    dcTerm H H A σ n =
      conj A H σ n ≫
        eqToHom (congrArg (fun K : Subgroup G => groupCohomology (Rep.res K.subtype A) n)
          (conjSubgroup_of_normal H σ)) := by
  have hK : Ksub H H σ = H := by
    rw [Ksub, conjSubgroup_of_normal H σ⁻¹, inf_idem]
  have hL : Lsub H H σ = H := by
    rw [Lsub, conjSubgroup_of_normal H σ, inf_idem]
  -- `res^H_{Kσ}` collapses to the `eqToHom` for `Kσ = H`.
  have hdcRes : dcRes H H A σ n = eqToHom (by rw [hK]) := by
    rw [dcRes]
    exact map_inclusion_eqToHom hK A n
  -- the corestriction tail collapses to the `eqToHom` for `Lσ = H`.
  have htail : dcTransport H H A σ n
        ≫ cor (Rep.res H.subtype A) ((Lsub H H σ).subgroupOf H) n
      = eqToHom (congrArg (fun K : Subgroup G => groupCohomology (Rep.res K.subtype A) n) hL) := by
    have hStop : (Lsub H H σ).subgroupOf H = ⊤ := by
      rw [hL]; exact Subgroup.subgroupOf_self H
    have hfin : Fintype (↑↑H ⧸ (⊤ : Subgroup ↑↑H)) :=
      hStop ▸ (inferInstance : Fintype (↑↑H ⧸ (Lsub H H σ).subgroupOf H))
    rw [cor_congr_subgroup (Rep.res H.subtype A) hStop n, cor_top (Rep.res H.subtype A) n,
      ← map_subgroupCongr_eqToHom (Rep.res H.subtype A) hStop n, dcTransport,
      ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr ?_ ?_ n) (map_subgroupCongr_eqToHom A hL n)
    · ext x; simp
    · ext x
      simp only [MulEquiv.toMonoidHom_eq_coe, res_obj_ρ, 
        Rep.hom_comp, IntertwiningMap.comp_toLinearMap,
        LinearMap.coe_comp, IntertwiningMap.coe_toLinearMap, Function.comp_apply]
      apply eq_of_heq
      simp []
      -- both transports have collapsed to `resMap _ (𝟙 _)`, which is the identity map
      rfl
  -- conjugation subgroup-transport for equal subgroups (local, since
  -- `conj_eqToHom_transport` is only defined later in the file).
  have hct : ∀ {K K' : Subgroup G} (h : K = K'),
      eqToHom (show groupCohomology (Rep.res K.subtype A) n
            = groupCohomology (Rep.res K'.subtype A) n by rw [h]) ≫ conj A K' σ n
        = conj A K σ n ≫ eqToHom (by rw [h]) := by
    intro K K' h; subst h; simp
  -- rewrite `conj A (Kσ) σ n` in terms of `conj A H σ n` via the transport.
  have hconjK : conj A (Ksub H H σ) σ n
      = eqToHom (by rw [hK]) ≫ conj A H σ n ≫ eqToHom (by rw [hK]) := by
    rw [← Category.assoc, hct hK, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [dcTerm, hdcRes]
  slice_lhs 4 5 => rw [htail]
  rw [hconjK]
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl,
    Category.id_comp]

end CorRes

/-! ## Compatibility of conjugation with inflation (`foundations:change-compat` (5))

The `inf` part of clause (5): `σ_*` commutes with `inf`. Unlike `res`, the source
of `inf^{G/H}_G` is *quotient*-group cohomology `Hⁿ(G/H, A^H)`, on which the
subgroup-based `conj` (`σ_*` on `Hⁿ(H, A|_H)`) cannot act; the correct source
`σ_*` is the quotient-group conjugation `conjQuot` built in
`CFT/Foundations/ChangeOfGroup.lean` (`foundations-9-1-1-2-1-1`).

The target `σ_*` on `Hⁿ(G, A)` is the whole-group conjugation induced by the
inner automorphism `MulAut.conj σ⁻¹ : G →* G` (`g ↦ σ⁻¹gσ`) paired with the
coefficient map `a ↦ σ·a` — the whole-group analogue of `conj`/`conjQuot` (the
subgroup `conj` specialises this pair to a subgroup; `conjQuot` descends it to the
quotient). We build it here because it is genuinely a distinct object from the
subgroup `conj`; it reuses the same compatible-pair recipe. -/

/-- The whole-group conjugation coefficient morphism `a ↦ σ·a`, a morphism of
`G`-representations `Rep.res (MulAut.conj σ⁻¹) A ⟶ A`.

Equivariance is `ρ(σ)·ρ(σ⁻¹gσ) = ρ(gσ) = ρ(g)·ρ(σ)`, the whole-group analogue of
the `conjCoeff`/`conjQuotCoeff` equivariance. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — whole-group conjugation coefficient
noncomputable def conjWholeCoeff (A : Rep k G) (σ : G) :
    Rep.res (MulAut.conj σ⁻¹ : G →* G) A ⟶ A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (A.ρ σ) <| by
    intro g v
    change A.ρ σ (A.ρ ((MulAut.conj σ⁻¹ : G →* G) g) v) = A.ρ g (A.ρ σ v)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    change σ * (σ⁻¹ * g * σ⁻¹⁻¹) = g * σ
    group

/-- Whole-group conjugation `σ_* : Hⁿ(G, A) → Hⁿ(G, A)`, the change-of-group map
induced by the compatible pair `(MulAut.conj σ⁻¹, conjWholeCoeff A σ)`. This is the
target `σ_*` in the `inf` half of clause (5); it is the whole-group instance of the
same recipe as `conj` (subgroup) and `conjQuot` (quotient). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — whole-group conjugation on Hⁿ(G, A)
noncomputable abbrev conjWhole (A : Rep k G) (σ : G) (n : ℕ) :
    groupCohomology A n ⟶ groupCohomology A n :=
  groupCohomology.map (MulAut.conj σ⁻¹ : G →* G) (conjWholeCoeff A σ) n

/-- The two group homomorphisms `G →* G/H` underlying the two composites of the
`inf`/`σ_*` square agree: both send `g ↦ σ⁻¹gσ mod H`.

* Top path `inf ≫ σ_*^G`: `(QuotientGroup.mk' H).comp (MulAut.conj σ⁻¹)`.
* Bottom path `conjQuot ≫ inf`: `(conjQuotHom H σ).comp (QuotientGroup.mk' (σHσ⁻¹))`. -/
theorem conjQuotHom_mk'_eq (H : Subgroup G) [H.Normal] (σ : G) :
    (conjQuotHom H σ).comp (QuotientGroup.mk' (conjSubgroup H σ)) =
      (QuotientGroup.mk' H).comp (MulAut.conj σ⁻¹ : G →* G) := by
  ext g
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, conjQuotHom_coe]
  congr 1
  change σ⁻¹ * g * σ = σ⁻¹ * g * σ⁻¹⁻¹
  group

-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default (measured by full-module rebuild); the former
-- `set_option maxHeartbeats 800000` for the nested `conjQuot`/`inf`/
-- `quotientToInvariants` defeq checks is no longer needed.
/-- **Conjugation commutes with inflation** (blueprint clause (5), `inf` part).
For a closed normal `H ◁ G` and `σ : G`, the square

```
Hⁿ(G/H, A^H)        --inf^{G/H}_G-->  Hⁿ(G, A)
   | σ_* (conjQuot)                      | σ_* (conjWhole)
Hⁿ(G/σHσ⁻¹, A^{σHσ⁻¹}) --inf-->       Hⁿ(G, A)
```

commutes: `inf^{G/H}_G ∘ σ_* = σ_* ∘ inf^{σHσ⁻¹}`. Here the source `σ_*` is the
quotient-group conjugation `conjQuot` and the target `σ_*` is the whole-group
conjugation `conjWhole`.

Visible on cochains (blueprint proof): both composites are the
`groupCohomology.map` of a single compatible pair over `g ↦ σ⁻¹gσ mod H`
(`conjQuotHom_mk'_eq`), so the identity closes by bifunctoriality of
`groupCohomology.map` (`map_comp`) plus the group/coefficient identification
(`groupCohomology.map_congr`). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — clause (5): σ_* commutes with inf
theorem conj_inf (A : Rep k G) (H : Subgroup G) [H.Normal] (σ : G) (n : ℕ) :
    conjQuot A H σ n ≫ inf A (conjSubgroup H σ) n =
      inf A H n ≫ conjWhole A σ n := by
  rw [conjQuot, inf, conjWhole, inf, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (conjQuotHom_mk'_eq H σ) ?_ n
  ext x
  rfl

/-- **Naturality of the single-step dimension-shift connecting map under
conjugation** (blueprint `foundations:conj`, Prop. 1.18, tex line 795; proof at
tex line 816; dimension shift `foundations:dim-shift`, tex line 665).

Conjugation by `σ ∈ G` induces a map of the defining short exact sequence
`0 → A → Ind_G(A) → A₁ → 0` restricted over `H` onto its restriction over
`σHσ⁻¹`, so the change-of-group map `σ_* = conj` commutes with the connecting
homomorphism `δ : Hⁿ(H, A₁) → Hⁿ⁺¹(H, A)`, giving the commuting square
`δ ≫ σ_*(A) = σ_*(A₁) ≫ δ`.

This is a thin specialization of the general, unconditional change-of-group
δ-naturality `CFT.Foundations.conj_comm_δ` to the shift SES
`shiftUpShortComplex A`: `shiftUpShortComplex_res_shortExact A H` is
definitionally `shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) H`,
and `(shiftUpShortComplex A).X₃ = shiftUp A`, `.X₁ = A`, so the square is
`(conj_comm_δ …).symm`.

Lives here (not in DimensionShift) because it consumes `conj_comm_δ` from this
file; DimensionShift is imported *by* ChangeCompat, so the dependency runs one
way only. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — δ ∘ σ_* = σ_* ∘ δ, single step
theorem conj_shiftUp_δ_naturality (A : Rep k G) (H : Subgroup G) (σ : G) (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl ≫ conj A H σ (n + 1)
      = conj (shiftUp A) H σ n ≫
          groupCohomology.δ (shiftUpShortComplex_res_shortExact A (conjSubgroup H σ)) n
            (n + 1) rfl :=
  (conj_comm_δ (shiftUpShortComplex_shortExact A) H σ n (n + 1) rfl).symm

set_option backward.isDefEq.respectTransparency false in
-- The term-mode whiskering across the `groupCohomology.δ` (`ShortComplex.X₁/X₃`) / `conj`
-- (`Rep.res`) boundary forces expensive `whnf` defeq checks, so the default
-- heartbeat budget is raised for this declaration.
set_option maxHeartbeats 300000 in
-- Induction on p chains groupCohomology.δ steps with degree eqToHom's, forcing repeated whnf defeq
-- checks.
/-- **Naturality of the iterated dimension-shift connecting map under
conjugation** (blueprint `foundations:conj`, Prop. 1.18, tex line 795; proof at
tex line 816; dimension shift `foundations:dim-shift`, tex line 665).

The iterate `δ^p : Hⁿ(H, A_p) → Hⁿ⁺ᵖ(H, A)` commutes with conjugation:
`δ^p ≫ σ_*(A) = σ_*(A_p) ≫ δ^p`. Proved by induction on `p` from the single-step
naturality `conj_shiftUp_δ_naturality` together with the degree-shift bookkeeping
of `shiftUpIter_δ`. This is the commuting square used in the triviality half of
`foundations:conj`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — δ^p ∘ σ_* = σ_* ∘ δ^p, iterated
theorem conj_shiftUpIter_δ_naturality (A : Rep k G) (H : Subgroup G) (σ : G) (n p : ℕ) :
    shiftUpIter_δ A H n p ≫ conj A H σ (n + p)
      = conj (shiftUpIter A p) H σ n ≫ shiftUpIter_δ A (conjSubgroup H σ) n p := by
  -- Commuting a degree-`eqToHom` past `conj` (both sides degenerate once the
  -- degree equality is substituted).
  have hcomm : ∀ (m m' : ℕ) (hm : m = m'),
      (eqToHom (by rw [hm]) : groupCohomology (Rep.res H.subtype A) m ⟶
          groupCohomology (Rep.res H.subtype A) m') ≫ conj A H σ m'
        = conj A H σ m ≫ (eqToHom (by rw [hm]) :
            groupCohomology (Rep.res (conjSubgroup H σ).subtype A) m ⟶
              groupCohomology (Rep.res (conjSubgroup H σ).subtype A) m') := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    simp only [shiftUpIter_δ, shiftUpIter_zero, Nat.add_zero]
    exact hcomm n (n + 0) (by omega)
  | succ p ih =>
    -- Single-step naturality, with explicit type so the `ShortComplex.map`
    -- universe metavariables are pinned (an un-annotated `have` leaves them stuck).
    have step :
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H) n (n + 1) rfl
            ≫ conj (shiftUpIter A p) H σ (n + 1)
          = conj (shiftUp (shiftUpIter A p)) H σ n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p)
              (conjSubgroup H σ))
                n (n + 1) rfl :=
      conj_shiftUp_δ_naturality (shiftUpIter A p) H σ n
    rw [shiftUpIter_δ, shiftUpIter_δ]
    simp only [Category.assoc]
    -- Commute the degree `eqToHom` past `conj`.
    rw [hcomm ((n + 1) + p) (n + (p + 1)) (by omega)]
    -- Right-whisker `step`. Built in term mode via `congrArg`, since `rw`/`simp`
    -- motives reject the defeq object identifications across the `groupCohomology.δ`/`conj`
    -- boundary (`groupCohomology.δ` is typed via `ShortComplex.X₁/X₃`, `conj`/`shiftUpIter_δ`
    -- via `Rep.res`).
    have hB : ∀ {Z : ModuleCat k}
        (h : groupCohomology (Rep.res (conjSubgroup H σ).subtype (shiftUpIter A p)) (n + 1) ⟶ Z),
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H) n (n + 1) rfl
            ≫ conj (shiftUpIter A p) H σ (n + 1) ≫ h
          = conj (shiftUp (shiftUpIter A p)) H σ n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p)
              (conjSubgroup H σ))
                n (n + 1) rfl ≫ h :=
      fun {Z} h =>
        (Category.assoc _ _ h).symm.trans ((congrArg (· ≫ h) step).trans (Category.assoc _ _ h))
    -- Whisker the induction hypothesis (at `n + 1`) by `groupCohomology.δ` on the left in term
    -- mode, then apply the whiskered single-step naturality.
    -- Whisker the induction hypothesis (at `n + 1`) by `groupCohomology.δ` on the left, then
    -- apply the whiskered single-step naturality. All whiskering is term mode
    -- (`congrArg`), tolerating the `resFunctor.obj`/`Rep.res` defeq inside the
    -- induction hypothesis and the `groupCohomology.δ`/`conj` boundary defeq inside `hB`.
    refine (congrArg
      (groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) H) n (n + 1) rfl ≫ ·)
      ?_).trans (hB _)
    exact (congrArg (· ≫ _) (ih (n + 1))).trans (Category.assoc _ _ _)

/-! ## Corestriction clauses of `foundations:change-compat`

The clauses of blueprint `foundations:change-compat` (blueprint.tex line 1023)
involving corestriction `cor` (`CFT.Foundations.cor`, from
`CFT/Foundations/Corestriction.lean`, an **open** subgroup so `[Fintype (G ⧸ H)]`):
naturality in `A`, compatibility with the connecting map `δ`, and the `cor` part
of clause (5). Clause (4) `inf∘cor = cor∘inf` needs the same group/coefficient
identification isos as inflation transitivity (`infTransCoeffIso`) and is built,
stated and proved in `foundations-9-1-4-4`; see the comment at the end of this
section. -/

/-- **Naturality of corestriction in `A`.** A morphism `φ : A ⟶ A'` of
`G`-modules induces a commuting square with `cor^H_G` (for an open subgroup
`H ⊆ G`):

```
Hⁿ(H, A|_H)   --cor^H_G-->   Hⁿ(G, A)
   | φ                          | φ
Hⁿ(H, A'|_H)  --cor^H_G-->   Hⁿ(G, A')
```

Unlike `res`/`inf`, `cor` is not itself a `groupCohomology.map`, so this is not
immediate from `map_comp`: it says the coset-transfer cochain map `corCochainMap`
is natural in the coefficient module. Proof deferred to `foundations-9-1-4-1`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of cor in A
theorem cor_naturality {A A' : Rep k G} (φ : A ⟶ A') (H : Subgroup G)
    [Fintype (G ⧸ H)] (n : ℕ) :
    cor A H n ≫ groupCohomology.map (MonoidHom.id G) φ n =
      groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n
        ≫ cor A' H n := by
  -- Reduce to the cochain level: `cor` and `map` are both `homologyMap`s, so by
  -- functoriality of `homologyMap` it suffices to check the naturality square of
  -- the coset-transfer cochain map `corCochainMap` against `cochainsMap φ`.
  -- The `H`-side cochain map, ascribed so `res (id H) (res H.subtype A)` unifies
  -- with `res H.subtype A` (as in the statement's `map (id H) (res φ)`).
  let cmH : groupCohomology.inhomogeneousCochains (Rep.res H.subtype A)
      ⟶ groupCohomology.inhomogeneousCochains (Rep.res H.subtype A') :=
    groupCohomology.cochainsMap (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ)
  have hcoch :
      corCochainMap A H ≫ groupCohomology.cochainsMap (MonoidHom.id G) φ =
        cmH ≫ corCochainMap A' H := by
    change corCochainMap A H ≫ groupCohomology.cochainsMap (MonoidHom.id G) φ =
        groupCohomology.cochainsMap (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ)
          ≫ corCochainMap A' H
    ext m x σ
    -- Both sides reduce definitionally to explicit coset sums: LHS applies `φ`
    -- to the coset-transfer sum, RHS is the coset-transfer sum of the
    -- pointwise-`φ` cochain. They agree by `φ`-linearity (`map_sum`) and the
    -- `G`-equivariance `hom_comm_apply φ` moving `φ` past each `A.ρ (corRep q)⁻¹`.
    change φ.hom (Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (corRep H q)⁻¹ (x (corArgs H m q σ)))
        = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A'.ρ (corRep H q)⁻¹ (φ.hom (x (corArgs H m q σ)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hom_comm_apply φ (corRep H q)⁻¹ _
  have e1 : cor A H n ≫ groupCohomology.map (MonoidHom.id G) φ n
      = HomologicalComplex.homologyMap
          (corCochainMap A H ≫ groupCohomology.cochainsMap (MonoidHom.id G) φ) n := by
    rw [HomologicalComplex.homologyMap_comp]; rfl
  have e2 : groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map φ) n
        ≫ cor A' H n
      = HomologicalComplex.homologyMap (cmH ≫ corCochainMap A' H) n := by
    rw [HomologicalComplex.homologyMap_comp]; rfl
  rw [e1, e2, hcoch]

/-- **Corestriction commutes with the connecting map `δ`** (blueprint clause (1),
`cor` part). For an **open** subgroup `H ⊆ G` and a short exact sequence
`0 → A → B → C → 0` of `G`-modules (`X : ShortComplex (Rep k G)`, `hX`), the
corestriction commutes with `δ` **unconditionally**:

```
Hⁱ(H, C|_H)  --δ_H-->  Hʲ(H, A|_H)
   | cor^H_G              | cor^H_G
Hⁱ(G, C)     --δ_G-->  Hʲ(G, A)
```

The `H`-side sequence `0 → A|_H → B|_H → C|_H → 0` is again short exact
(`resFunctor_map_shortExact`), so both connecting maps are defined; `cor` is a
morphism of complexes for each fixed module and hence commutes with the
snake-lemma `δ`. Proof deferred to `foundations-9-1-4-2`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — clause (1): δ∘cor = cor∘δ
theorem cor_δ {X : ShortComplex (Rep k G)} (hX : X.ShortExact) (H : Subgroup G)
    [Fintype (G ⧸ H)] (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ (resFunctor_map_shortExact H.subtype hX) i j hij ≫ cor X.X₁ H j =
      cor X.X₃ H i ≫ groupCohomology.δ hX i j hij := by
  -- The morphism of short exact sequences of cochain complexes induced by `cor`:
  -- over `H` on the source (the restricted SES), over `G` on the target, with
  -- each vertical map the coset-transfer cochain map `corCochainMap`. Its
  -- commutation squares are the module-naturality of `corCochainMap`.
  let φ : (X.map (Rep.resFunctor H.subtype)).map (groupCohomology.cochainsFunctor k H) ⟶
      X.map (groupCohomology.cochainsFunctor k G) :=
    { τ₁ := corCochainMap X.X₁ H
      τ₂ := corCochainMap X.X₂ H
      τ₃ := corCochainMap X.X₃ H
      comm₁₂ := (corCochainMap_naturality X.f H).symm
      comm₂₃ := (corCochainMap_naturality X.g H).symm }
  -- Snake-lemma naturality of `δ` for this group-changing morphism of SES of
  -- cochain complexes; `cor = homologyMap corCochainMap` by definition.
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (groupCohomology.map_cochainsFunctor_shortExact (resFunctor_map_shortExact H.subtype hX))
    (groupCohomology.map_cochainsFunctor_shortExact hX) i j hij

/-! ### General `δ`-naturality of `groupCohomology.map` along an arbitrary group hom

`res_comm_δ`, `conj_comm_δ` and `cor_δ` are all instances of a single fact: a
group homomorphism `f : G' →* G` together with a compatible family of coefficient
morphisms `φᵢ : res f X.Xᵢ ⟶ Yᵢ` turning a short exact sequence `X` of
`G`-modules into a short exact sequence `Y` of `G'`-modules assembles into a
group-changing morphism of short exact sequences of cochain complexes
(`cochainsMap f φ·`), so the snake-lemma connecting map `δ` is natural along it.
This is the general lemma; the two `groupCohomology.map`-shaped factors of
`dcTerm` (`dcRes`, `dcTransport`) are specializations of it, discharged below. -/

/-- **`δ`-naturality of `groupCohomology.map` along an arbitrary group hom.**
For a group homomorphism `f : G' →* G`, a short exact sequence
`X : ShortComplex (Rep k G)` (`hX`), a short exact sequence
`Y : ShortComplex (Rep k G')` (`hY`), and a compatible family of coefficient
morphisms `φ₁ φ₂ φ₃` (`φᵢ : res f X.Xᵢ ⟶ Yᵢ`) making the two squares
`h₁₂ : (res f) X.f ≫ φ₂ = φ₁ ≫ Y.f`, `h₂₃ : (res f) X.g ≫ φ₃ = φ₂ ≫ Y.g`
commute, the induced maps `groupCohomology.map f φᵢ` commute with the connecting
maps:

```
Hⁱ(G, X₃) --δ_X--> Hʲ(G, X₁)
   | map f φ₃          | map f φ₁
Hⁱ(G', Y₃) --δ_Y--> Hʲ(G', Y₁)
```

This generalizes `res_comm_δ` (`f = H.subtype`, `φ = 𝟙`), `conj_comm_δ`
(`f = conjHom H σ`, `φ = conjCoeff`) and `cor_δ`; the proof is theirs, built once:
the `cochainsMap f φ·` assemble into a morphism of short exact sequences of
cochain complexes (`cochainsMap_comp` + the two compatibility squares), and
`HomologicalComplex.HomologySequence.δ_naturality` applies. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — general δ-naturality
theorem map_comm_δ {G' : Type u} [Group G'] (f : G' →* G)
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    {Y : ShortComplex (Rep.{u} k G')} (hY : Y.ShortExact)
    (φ₁ : Rep.res f X.X₁ ⟶ Y.X₁) (φ₂ : Rep.res f X.X₂ ⟶ Y.X₂)
    (φ₃ : Rep.res f X.X₃ ⟶ Y.X₃)
    (h₁₂ : (Rep.resFunctor f).map X.f ≫ φ₂ = φ₁ ≫ Y.f)
    (h₂₃ : (Rep.resFunctor f).map X.g ≫ φ₃ = φ₂ ≫ Y.g)
    (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.map f φ₃ i ≫ groupCohomology.δ hY i j hij =
      groupCohomology.δ hX i j hij ≫ groupCohomology.map f φ₁ j := by
  -- The group-changing morphism of short exact sequences of cochain complexes:
  -- over `G` on the source, over `G'` on the target, with vertical maps
  -- `cochainsMap f φ·`. Its commutation squares are `h₁₂`/`h₂₃` fed through
  -- `cochainsMap_comp`.
  let Φ : X.map (groupCohomology.cochainsFunctor k G) ⟶
      Y.map (groupCohomology.cochainsFunctor k G') :=
    { τ₁ := groupCohomology.cochainsMap f φ₁
      τ₂ := groupCohomology.cochainsMap f φ₂
      τ₃ := groupCohomology.cochainsMap f φ₃
      comm₁₂ := by
        change groupCohomology.cochainsMap f φ₁
              ≫ groupCohomology.cochainsMap (MonoidHom.id G') Y.f
            = groupCohomology.cochainsMap (MonoidHom.id G) X.f
              ≫ groupCohomology.cochainsMap f φ₂
        rw [← groupCohomology.cochainsMap_comp, ← groupCohomology.cochainsMap_comp]
        exact (congrArg (groupCohomology.cochainsMap f) h₁₂).symm
      comm₂₃ := by
        change groupCohomology.cochainsMap f φ₂
              ≫ groupCohomology.cochainsMap (MonoidHom.id G') Y.g
            = groupCohomology.cochainsMap (MonoidHom.id G) X.g
              ≫ groupCohomology.cochainsMap f φ₃
        rw [← groupCohomology.cochainsMap_comp, ← groupCohomology.cochainsMap_comp]
        exact (congrArg (groupCohomology.cochainsMap f) h₂₃).symm }
  exact (HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupCohomology.map_cochainsFunctor_shortExact hX)
    (groupCohomology.map_cochainsFunctor_shortExact hY) i j hij).symm

/-! ### `δ`-compatibility of the `dcRes`/`dcTransport` factors of `dcTerm`

The two `groupCohomology.map`-shaped factors of the double-coset term `dcTerm`
(`CFT/Foundations/DoubleCoset.lean`) are instances of `map_comm_δ`, specialized
to the restricted defining short exact sequence `shiftUpShortComplex_res_*`.
Stated in the `groupCohomology.δ ≫ factor = factor ≫ groupCohomology.δ` orientation of
`conj_shiftUp_δ_naturality`, so the induction task `foundations-9-2-3-2-2` can
tile them with `res_comm_δ`, `conj_comm_δ`, `cor_δ`. -/

/-- **`δ`-compatibility of `dcRes`.** The internal restriction
`dcRes = groupCohomology.map (Subgroup.inclusion (Ksub_le_V …)) (𝟙 _)` commutes
with the connecting map `δ` of the restricted defining sequence, at `V` on the
source side and at `Kσ = V ∩ σ⁻¹Uσ` on the target side. A specialization of
`map_comm_δ` with the identity coefficient morphisms (`res` of a fixed module),
mirroring `res_comm_δ`. -/
-- blueprint.tex foundations:double-coset — δ-compat of the `res^V_{Kσ}` factor
theorem dcRes_shiftUp_δ_naturality (U V : Subgroup G) (A : Rep.{u} k G) (σ : G) (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A V) n (n + 1) rfl
        ≫ dcRes U V A σ (n + 1)
      = dcRes U V (shiftUp A) σ n
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A (Ksub U V σ)) n (n + 1) rfl :=
  (map_comm_δ (Subgroup.inclusion (Ksub_le_V U V σ))
    (shiftUpShortComplex_res_shortExact A V)
    (shiftUpShortComplex_res_shortExact A (Ksub U V σ))
    (𝟙 _) (𝟙 _) (𝟙 _)
    (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl)
    n (n + 1) rfl).symm

-- blueprint.tex foundations:double-coset — the `eqToHom` coefficient of `dcTransport`
/-- The coefficient morphism of `dcTransport` at an arbitrary module `B`: the
`eqToHom` identifying `res f (res Lσ B)` with `res (Lσ.subgroupOf U) (res U B)`,
for `f = (subgroupOfEquivOfLe …).toMonoidHom`. By proof irrelevance of
`eqToHom`, `dcTransport U V B σ n = groupCohomology.map f (dcTransportCoeff …) n`
(`dcTransport_eq_map`), so it is exactly the coefficient family fed to
`map_comm_δ`. -/
noncomputable def dcTransportCoeff (U V : Subgroup G) (σ : G) (B : Rep.{u} k G) :
    Rep.res (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
        (Rep.res (Lsub U V σ).subtype B)
      ⟶ Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype B) :=
  eqToHom (by
    rw [show Rep.res (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
          (Rep.res (Lsub U V σ).subtype B)
        = Rep.res ((Lsub U V σ).subtype.comp
            (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom) B from rfl,
      show Rep.res ((Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype B)
        = Rep.res (U.subtype.comp ((Lsub U V σ).subgroupOf U).subtype) B from rfl]
    congr 1)

/-- `dcTransport` is `groupCohomology.map` of the coefficient `dcTransportCoeff`;
true by proof irrelevance of the `eqToHom` type-equality proofs. -/
theorem dcTransport_eq_map (U V : Subgroup G) (B : Rep.{u} k G) (σ : G) (n : ℕ) :
    dcTransport U V B σ n
      = groupCohomology.map (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
          (dcTransportCoeff U V σ B) n :=
  rfl

/-- **`δ`-compatibility of `dcTransport`.** The coefficient/subgroup transport
`dcTransport = groupCohomology.map (subgroupOfEquivOfLe …).toMonoidHom (eqToHom …)`
commutes with the connecting map `δ` of the restricted defining sequence, at `Lσ`
on the source side and at `Lσ.subgroupOf U` (with coefficients `A|_U`) on the
target side. A specialization of `map_comm_δ`; the `eqToHom` coefficient factor is
threaded through unchanged.

blueprint.tex foundations:double-coset — δ-compat of the `subgroupOf` transport factor. -/
theorem dcTransport_shiftUp_δ_naturality (U V : Subgroup G) (A : Rep.{u} k G) (σ : G)
    (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A (Lsub U V σ)) n (n + 1) rfl
        ≫ dcTransport U V A σ (n + 1)
      = dcTransport U V (shiftUp A) σ n
        ≫ groupCohomology.δ ((shiftUpShortComplex_res_shortExact A U).map_of_exact
            (Rep.resFunctor ((Lsub U V σ).subgroupOf U).subtype)) n (n + 1) rfl := by
  rw [dcTransport_eq_map, dcTransport_eq_map]
  exact (map_comm_δ (Subgroup.subgroupOfEquivOfLe (Lsub_le_U U V σ)).toMonoidHom
    (shiftUpShortComplex_res_shortExact A (Lsub U V σ))
    ((shiftUpShortComplex_res_shortExact A U).map_of_exact
      (Rep.resFunctor ((Lsub U V σ).subgroupOf U).subtype))
    (dcTransportCoeff U V σ A)
    (dcTransportCoeff U V σ (shiftUpShortComplex A).X₂)
    (dcTransportCoeff U V σ (shiftUp A))
    (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl)
    n (n + 1) rfl).symm

/-! ### The double-coset formula (`foundations:double-coset`, blueprint.tex:824)

The all-degree double-coset formula `res^G_U ∘ cor^V_G = Σ_σ dcTerm` is proved here
(and not in `DoubleCoset.lean`, which only carries its degree-0 base case and the
definitions) because the proof is the dimension-shift induction of
`foundations:dim-shift`, tiling the per-factor δ-naturality squares established
above (`dcRes_shiftUp_δ_naturality`, `conj_shiftUp_δ_naturality`, `cor_δ`,
`dcTransport_shiftUp_δ_naturality`) — all `groupCohomology.map`/`δ` facts that
depend on the long-exact-sequence and dimension-shift machinery importing
`DoubleCoset.lean`. Placing the assembly here avoids a circular import. -/

/-- Transport of the connecting map `δ` of the restricted shift SES along an
equality of subgroups `K = K'`: the square relating `δ` over `K` and over `K'`
(via the `eqToHom` subgroup transports on source and target) commutes. Proved by
substituting `K = K'`. This is the `δ`-analogue of `conj_eqToHom_transport`; it
threads the `eqToHom (conjSubgroup_Ksub …)` factor of `dcTerm` through the
induction. -/
-- blueprint.tex foundations:double-coset — δ-transport across `conjSubgroup Kσ σ = Lσ`
theorem shiftUp_δ_eqToHom_subgroup (B : Rep.{u} k G) {K K' : Subgroup G} (h : K = K')
    (n : ℕ) :
    (groupCohomology.δ (shiftUpShortComplex_res_shortExact B K) n (n + 1) rfl : groupCohomology
      (Rep.res K.subtype (shiftUp B)) n
            ⟶ groupCohomology (Rep.res K.subtype B) (n + 1))
        ≫ eqToHom (show groupCohomology (Rep.res K.subtype B) (n + 1)
            = groupCohomology (Rep.res K'.subtype B) (n + 1) by rw [h])
      = eqToHom (show groupCohomology (Rep.res K.subtype (shiftUp B)) n
            = groupCohomology (Rep.res K'.subtype (shiftUp B)) n by rw [h])
        ≫ (groupCohomology.δ (shiftUpShortComplex_res_shortExact B K') n
          (n + 1) rfl : groupCohomology (Rep.res K'.subtype (shiftUp B)) n
              ⟶ groupCohomology (Rep.res K'.subtype B) (n + 1)) := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Single-step δ-naturality of `dcTerm`.** The double-coset summand
`dcTerm A U V σ = cor^{Lσ}_U ∘ σ_* ∘ res^V_{Kσ}` (`DoubleCoset.lean`) commutes with
the single-step dimension-shift connecting map `δ`, at `V` on the source and `U`
on the target:
`δ_V ≫ dcTerm(A)_{n+1} = dcTerm(shiftUp A)_n ≫ δ_U`. Obtained by tiling the
per-factor δ-squares of `dcRes`, `conj`, the `eqToHom` subgroup transport,
`dcTransport` and `cor`. -/
-- blueprint.tex foundations:double-coset — δ ∘ dcTerm = dcTerm ∘ δ, single step
theorem dcTerm_shiftUp_δ_naturality (U V : Subgroup G) (A : Rep.{u} k G) (σ : G)
    [Fintype (G ⧸ V)] (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A V) n (n + 1) rfl
        ≫ dcTerm U V A σ (n + 1)
      = dcTerm U V (shiftUp A) σ n
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A U) n (n + 1) rfl := by
  simp only [dcTerm]
  have whisk : ∀ {P Q R S W : ModuleCat k} {u : P ⟶ Q} {v : Q ⟶ R} {w : P ⟶ S}
      {x : S ⟶ R} (t : R ⟶ W), u ≫ v = w ≫ x → u ≫ v ≫ t = w ≫ x ≫ t :=
    fun t s => (Category.assoc _ _ t).symm.trans
      ((congrArg (· ≫ t) s).trans (Category.assoc _ _ t))
  have e4 := cor_δ (shiftUpShortComplex_res_shortExact A U)
    ((Lsub U V σ).subgroupOf U) n (n + 1) rfl
  have e3 := (whisk _ (dcTransport_shiftUp_δ_naturality U V A σ n)).trans
    (congrArg (fun m => _ ≫ m) e4)
  have e2 := (whisk _ (shiftUp_δ_eqToHom_subgroup A (conjSubgroup_Ksub U V σ) n)).trans
    (congrArg (fun m => _ ≫ m) e3)
  have e1 := (whisk _ (conj_shiftUp_δ_naturality A (Ksub U V σ) σ n)).trans
    (congrArg (fun m => _ ≫ m) e2)
  exact (whisk _ (dcRes_shiftUp_δ_naturality U V A σ n)).trans
    (congrArg (fun m => _ ≫ m) e1)

set_option backward.isDefEq.respectTransparency false in
/-- **Iterated δ-naturality of `dcTerm`.** The iterate `δ^p` commutes with
`dcTerm`: `δ^p_V ≫ dcTerm(A)_{n+p} = dcTerm(A_p)_n ≫ δ^p_U`, where `A_p =
shiftUpIter A p`. Proved by induction on `p` from the single step
`dcTerm_shiftUp_δ_naturality`, mirroring `conj_shiftUpIter_δ_naturality`. -/
-- blueprint.tex foundations:double-coset — δ^p ∘ dcTerm = dcTerm ∘ δ^p, iterated
theorem dcTerm_shiftUpIter_δ_naturality (U V : Subgroup G) (A : Rep.{u} k G) (σ : G)
    [Fintype (G ⧸ V)] (n p : ℕ) :
    shiftUpIter_δ A V n p ≫ dcTerm U V A σ (n + p)
      = dcTerm U V (shiftUpIter A p) σ n ≫ shiftUpIter_δ A U n p := by
  have hcomm : ∀ (m m' : ℕ) (hm : m = m'),
      (eqToHom (by rw [hm]) : groupCohomology (Rep.res V.subtype A) m ⟶
          groupCohomology (Rep.res V.subtype A) m') ≫ dcTerm U V A σ m'
        = dcTerm U V A σ m ≫ (eqToHom (by rw [hm]) :
            groupCohomology (Rep.res U.subtype A) m
              ⟶ groupCohomology (Rep.res U.subtype A) m') := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    simp only [shiftUpIter_δ, shiftUpIter_zero, Nat.add_zero]
    exact hcomm n (n + 0) (by omega)
  | succ p ih =>
    have step :
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl
            ≫ dcTerm U V (shiftUpIter A p) σ (n + 1)
          = dcTerm U V (shiftUp (shiftUpIter A p)) σ n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) U) n
              (n + 1) rfl :=
      dcTerm_shiftUp_δ_naturality U V (shiftUpIter A p) σ n
    rw [shiftUpIter_δ, shiftUpIter_δ]
    simp only [Category.assoc]
    rw [hcomm ((n + 1) + p) (n + (p + 1)) (by omega)]
    have hB : ∀ {Z : ModuleCat k}
        (h : groupCohomology (Rep.res U.subtype (shiftUpIter A p)) (n + 1) ⟶ Z),
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl
            ≫ dcTerm U V (shiftUpIter A p) σ (n + 1) ≫ h
          = dcTerm U V (shiftUp (shiftUpIter A p)) σ n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) U) n
              (n + 1) rfl
              ≫ h :=
      fun {Z} h =>
        (Category.assoc _ _ h).symm.trans ((congrArg (· ≫ h) step).trans (Category.assoc _ _ h))
    refine (congrArg
      (groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl ≫ ·)
      ?_).trans (hB _)
    exact (congrArg (· ≫ _) (ih (n + 1))).trans (Category.assoc _ _ _)

/-- Additivity form of `dcTerm_shiftUpIter_δ_naturality`: `δ^p` commutes with the
full double-coset sum, moving through `∑` by additivity. -/
-- blueprint.tex foundations:double-coset — δ^p ∘ (Σ_σ dcTerm) = (Σ_σ dcTerm) ∘ δ^p
theorem dcTerm_sum_shiftUpIter_δ_naturality (U V : Subgroup G) (A : Rep.{u} k G)
    [Fintype (G ⧸ V)] (n p : ℕ) :
    shiftUpIter_δ A V n p
        ≫ (∑ q : DoubleCoset.Quotient (U : Set G) V, dcTerm U V A (dcRep U V q) (n + p))
      = (∑ q : DoubleCoset.Quotient (U : Set G) V,
            dcTerm U V (shiftUpIter A p) (dcRep U V q) n)
        ≫ shiftUpIter_δ A U n p := by
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl
    (fun q _ => dcTerm_shiftUpIter_δ_naturality U V A (dcRep U V q) n p)

set_option maxHeartbeats 300000 in
-- Term-mode congrArg chain must defeq-check two syntactically different groupCohomology.δ
-- presentations.
/-- **Single-step δ-naturality of `cor^V_G ∘ res^G_U`** (the LHS of the
double-coset formula). The composite `cor^V_G ≫ res^G_U : Hⁿ(V,A) → Hⁿ(U,A)`
commutes with the single-step connecting map `δ`, at `V` on the source and `U` on
the target. Obtained by composing `cor_δ` (moving `cor` past `δ` from `V` to `G`)
with `res_comm_δ` (moving `res` past `δ` from `G` to `U`). This is the LHS
analogue of the tiled `dcTerm_shiftUp_δ_naturality`. -/
-- blueprint.tex foundations:double-coset — δ ∘ (cor∘res) = (cor∘res) ∘ δ, single step
theorem corRes_shiftUp_δ_naturality (A : Rep.{u} k G) (U V : Subgroup G)
    [Fintype (G ⧸ V)] (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A V) n (n + 1) rfl
        ≫ (cor A V (n + 1) ≫ res A U (n + 1))
      = (cor (shiftUp A) V n ≫ res (shiftUp A) U n)
        ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact A U) n (n + 1) rfl := by
  have hcor : groupCohomology.δ (shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) V)
        n (n + 1) rfl ≫ cor A V (n + 1)
      = cor (shiftUp A) V n ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
    cor_δ (shiftUpShortComplex_shortExact A) V n (n + 1) rfl
  have hres : res (shiftUp A) U n
        ≫ groupCohomology.δ (shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) U) n
          (n + 1) rfl
      = groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl ≫ res A U (n + 1) :=
    res_comm_δ (shiftUpShortComplex_shortExact A) U n (n + 1) rfl
  exact
    (Category.assoc (groupCohomology.δ (shiftUpShortComplex_res_shortExact A V) n (n + 1) rfl)
      (cor A V (n + 1)) (res A U (n + 1))).symm.trans
      ((congrArg (· ≫ res A U (n + 1)) hcor).trans
        ((Category.assoc (cor (shiftUp A) V n)
            (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl) (res A U
              (n + 1))).trans
          ((congrArg (cor (shiftUp A) V n ≫ ·) hres.symm).trans
            (Category.assoc (cor (shiftUp A) V n) (res (shiftUp A) U n)
              (groupCohomology.δ (shiftUpShortComplex_res_shortExact A U) n (n + 1) rfl)).symm)))

/-- The LHS of the double-coset formula as a single named morphism
`corRes A U V n = cor^V_G ≫ res^G_U : Hⁿ(V,A) → Hⁿ(U,A)`. Packaged as a `def`
(opaque codomain) rather than the raw composite so that its δ-naturality can be
composed with the restricted iterated connecting map `shiftUpIter_δ` without the
universe-inference friction that unfolding the `res` abbrev next to
`shiftUpIter_δ` would trigger — exactly the packaging `dcTerm` already uses. -/
-- blueprint.tex foundations:double-coset — the LHS `res^G_U ∘ cor^V_G`
noncomputable def corRes (A : Rep.{u} k G) (U V : Subgroup G) [Fintype (G ⧸ V)]
    (n : ℕ) : groupCohomology (Rep.res V.subtype A) n ⟶ groupCohomology (Rep.res U.subtype A) n :=
  cor A V n ≫ res A U n

set_option backward.isDefEq.respectTransparency false in
/-- **Iterated δ-naturality of `cor^V_G ∘ res^G_U`.** `δ^p_V ≫ corRes(A)_{n+p} =
corRes(A_p)_n ≫ δ^p_U`, by induction on `p` from `corRes_shiftUp_δ_naturality`,
mirroring `dcTerm_shiftUpIter_δ_naturality`. -/
-- blueprint.tex foundations:double-coset — δ^p ∘ (cor∘res) = (cor∘res) ∘ δ^p
theorem corRes_shiftUpIter_δ_naturality (A : Rep.{u} k G) (U V : Subgroup G)
    [Fintype (G ⧸ V)] (n p : ℕ) :
    shiftUpIter_δ A V n p ≫ corRes A U V (n + p)
      = corRes (shiftUpIter A p) U V n ≫ shiftUpIter_δ A U n p := by
  have hcomm : ∀ (m m' : ℕ) (hm : m = m'),
      (eqToHom (by rw [hm]) : groupCohomology (Rep.res V.subtype A) m ⟶
          groupCohomology (Rep.res V.subtype A) m') ≫ corRes A U V m'
        = corRes A U V m
          ≫ (eqToHom (by rw [hm]) :
              groupCohomology (Rep.res U.subtype A) m
                ⟶ groupCohomology (Rep.res U.subtype A) m') := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    simp only [shiftUpIter_δ, shiftUpIter_zero, Nat.add_zero]
    exact hcomm n (n + 0) (by omega)
  | succ p ih =>
    have step :
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl
            ≫ corRes (shiftUpIter A p) U V (n + 1)
          = corRes (shiftUp (shiftUpIter A p)) U V n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) U) n
              (n + 1) rfl := by
      simp only [corRes]
      exact corRes_shiftUp_δ_naturality (shiftUpIter A p) U V n
    rw [shiftUpIter_δ, shiftUpIter_δ]
    simp only [Category.assoc]
    rw [hcomm ((n + 1) + p) (n + (p + 1)) (by omega)]
    have hB : ∀ {Z : ModuleCat k}
        (h : groupCohomology (Rep.res U.subtype (shiftUpIter A p)) (n + 1) ⟶ Z),
        groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl
            ≫ corRes (shiftUpIter A p) U V (n + 1) ≫ h
          = corRes (shiftUp (shiftUpIter A p)) U V n
            ≫ groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) U) n
              (n + 1) rfl
              ≫ h :=
      fun {Z} h => (Category.assoc _ _ h).symm.trans ((congrArg (· ≫ h) step).trans
        (Category.assoc _ _ h))
    refine (congrArg
      (groupCohomology.δ (shiftUpShortComplex_res_shortExact (shiftUpIter A p) V) n (n + 1) rfl ≫ ·)
      ?_).trans (hB _)
    exact (congrArg (· ≫ _) (ih (n + 1))).trans (Category.assoc _ _ _)

-- blueprint.tex foundations:double-coset (blueprint.tex:824, Prop.)
/-- **Double-coset formula.** For subgroups `U V : Subgroup G` with `V` open
(finite index), the composite `res^G_U ∘ cor^V_G` decomposes as a sum over the
finite double-coset space `U\G/V`:
`res^G_U ∘ cor^V_G = Σ_σ cor^{U∩σVσ⁻¹}_U ∘ σ_* ∘ res^V_{V∩σ⁻¹Uσ}`, where `σ`
runs over the representatives `dcRep` of `U\G/V` and each summand is
`dcTerm A U V σ n`. Proved by the dimension-shift induction of
`foundations:dim-shift`: the iterated connecting map `δ^n_V` is surjective
(`shiftUpIter_δ_surjective`, degree 0), so it suffices to precompose both sides
with it; the δ-naturality squares `corRes_shiftUpIter_δ_naturality` (LHS) and
`dcTerm_sum_shiftUpIter_δ_naturality` (RHS) then reduce the identity to the
degree-0 base case `res_cor_eq_sum_dcTerm_zero` for `A_n = shiftUpIter A n`. -/
theorem res_cor_eq_sum_dcTerm (U V : Subgroup G) (A : Rep.{u} k G) [Fintype (G ⧸ V)]
    (n : ℕ) :
    cor A V n ≫ res A U n
      = ∑ q : DoubleCoset.Quotient (U : Set G) V, dcTerm U V A (dcRep U V q) n := by
  have : Epi (shiftUpIter_δ A V 0 n) := shiftUpIter_δ_surjective A V n
  have natL := corRes_shiftUpIter_δ_naturality A U V 0 n
  have natR := dcTerm_sum_shiftUpIter_δ_naturality U V A 0 n
  simp only [corRes] at natL
  rw [res_cor_eq_sum_dcTerm_zero U V (shiftUpIter A n)] at natL
  rw [show n = 0 + n from (Nat.zero_add n).symm]
  refine (cancel_epi (shiftUpIter_δ A V 0 n)).1 ?_
  rw [natL]
  exact natR.symm

/-! ### `δ`-naturality of `res ∘ cor` for the dimension-shift SES

For the degree-0→all-degrees transfer of `res∘cor = [G:H]` (blueprint
`foundations:cor-res`) we need that the endomorphism `res^G_H ∘ cor^H_G` of
`Hⁿ(G, –)` commutes with the whole-group dimension-shift connecting map `δ`
(`shiftUpIter_δ_G`, `DimensionShift.lean`). Both factors already commute with
`δ`: `res` via `res_comm_δ` and `cor` via `cor_δ`, so their composite does too.
This is the `res`/`cor` analogue of `conj_shiftUp_δ_naturality` /
`conj_shiftUpIter_δ_naturality`. -/

-- The term-mode composite crosses the `ShortComplex.X₁/X₃` vs `A`/`shiftUp A`
-- defeq boundary repeatedly, forcing costly `whnf` checks; measured to need a
-- small budget bump above the 200000 default (fails at 200000, passes at 300000).
set_option maxHeartbeats 300000 in
-- Term-mode congrArg chain forces repeated whnf across the X₁/X₃ vs A/shiftUp A defeq boundary.
/-- **Single-step `δ`-naturality of `res ∘ cor`** for the whole-group defining
sequence `0 → A → Ind_G(A) → A₁ → 0`. The endomorphism `res^G_H ≫ cor^H_G`
commutes with the single-step connecting map `δ : Hⁿ(G, A₁) → Hⁿ⁺¹(G, A)`:
`δ ≫ (res∘cor)(A) = (res∘cor)(A₁) ≫ δ`. Obtained by composing `cor_δ` (moving
`cor` past `δ` into the restricted `δ`) with `res_comm_δ` (moving `res` past the
restricted `δ` back into the whole-group `δ`).
-- blueprint.tex foundations:cor-res (Cor. 1.21); foundations:dim-shift -/
theorem resCor_shiftUp_δ_naturality (A : Rep.{u} k G) (H : Subgroup G)
    [Fintype (G ⧸ H)] (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
        ≫ (res A H (n + 1) ≫ cor A H (n + 1))
      = (res (shiftUp A) H n ≫ cor (shiftUp A) H n)
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl := by
  -- Re-express `cor_δ`'s restricted `δ` (built via `resFunctor_map_shortExact`)
  -- through `shortExact_map_resFunctor` — the same `δ` by proof irrelevance
  -- (`ShortExact` is a `Prop`) — so it matches the `δ` used by `res_comm_δ`.
  have hcor : groupCohomology.δ (shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) H)
        n (n + 1) rfl ≫ cor A H (n + 1)
      = cor (shiftUp A) H n ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
    cor_δ (shiftUpShortComplex_shortExact A) H n (n + 1) rfl
  -- `res_comm_δ` typed via `ShortComplex.X₁/X₃`; re-ascribe through `A`/`shiftUp A`.
  have hres : res (shiftUp A) H n
        ≫ groupCohomology.δ (shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) H) n
          (n + 1) rfl
      = groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl ≫ res A H (n + 1) :=
    res_comm_δ (shiftUpShortComplex_shortExact A) H n (n + 1) rfl
  -- Term-mode chain (via `congrArg`/`Category.assoc`) to tolerate the
  -- `ShortComplex.X₁/X₃` vs `A`/`shiftUp A` defeq that trips up `rw`'s `kabstract`.
  exact
    (Category.assoc (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl)
      (res A H (n + 1)) (cor A H (n + 1))).symm.trans
      ((congrArg (· ≫ cor A H (n + 1)) hres.symm).trans
        ((Category.assoc (res (shiftUp A) H n)
            (groupCohomology.δ (shortExact_map_resFunctor (shiftUpShortComplex_shortExact A) H) n
              (n + 1) rfl)
            (cor A H (n + 1))).trans
          ((congrArg (res (shiftUp A) H n ≫ ·) hcor).trans
            (Category.assoc (res (shiftUp A) H n) (cor (shiftUp A) H n)
              (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl)).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- **Iterated `δ`-naturality of `res ∘ cor`** (blueprint `foundations:cor-res`,
Cor. 1.21; dimension shift `foundations:dim-shift`). The endomorphism
`res^G_H ≫ cor^H_G` commutes with the whole-group iterated dimension-shift
`δ^p : Hⁿ(G, A_p) → Hⁿ⁺ᵖ(G, A)` (`shiftUpIter_δ_G`):
`δ^p ≫ (res∘cor)(A) = (res∘cor)(A_p) ≫ δ^p`. Proved by induction on `p` from the
single-step naturality `resCor_shiftUp_δ_naturality`, mirroring
`conj_shiftUpIter_δ_naturality`. This is the commuting square that propagates the
degree-0 identity `res∘cor = [G:H]` to all degrees. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — δ^p ∘ (res∘cor) = (res∘cor) ∘ δ^p
theorem resCor_shiftUpIter_δ_naturality (A : Rep.{u} k G) (H : Subgroup G)
    [Fintype (G ⧸ H)] (n p : ℕ) :
    shiftUpIter_δ_G A n p ≫ (res A H (n + p) ≫ cor A H (n + p))
      = (res (shiftUpIter A p) H n ≫ cor (shiftUpIter A p) H n)
        ≫ shiftUpIter_δ_G A n p := by
  -- Commuting a degree-`eqToHom` past the endomorphism `res∘cor`.
  have hcomm : ∀ (m m' : ℕ) (hm : m = m'),
      (eqToHom (by rw [hm]) : groupCohomology A m ⟶ groupCohomology A m')
          ≫ (res A H m' ≫ cor A H m')
        = (res A H m ≫ cor A H m)
          ≫ (eqToHom (by rw [hm]) : groupCohomology A m ⟶ groupCohomology A m') := by
    intro m m' hm; subst hm; simp
  induction p generalizing n with
  | zero =>
    simp only [shiftUpIter_δ_G, shiftUpIter_zero, Nat.add_zero]
    exact hcomm n (n + 0) (by omega)
  | succ p ih =>
    have step :
        groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl
            ≫ (res (shiftUpIter A p) H (n + 1) ≫ cor (shiftUpIter A p) H (n + 1))
          = (res (shiftUp (shiftUpIter A p)) H n ≫ cor (shiftUp (shiftUpIter A p)) H n)
            ≫ groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl :=
      resCor_shiftUp_δ_naturality (shiftUpIter A p) H n
    rw [shiftUpIter_δ_G]
    simp only [Category.assoc]
    rw [hcomm ((n + 1) + p) (n + (p + 1)) (by omega)]
    -- Whisker the single-step naturality by an arbitrary tail `h` (term mode, so
    -- the `ShortComplex.X₁/X₃` vs `A`/`shiftUp A` defeq is tolerated).
    have hB : ∀ {Z : ModuleCat k}
        (h : groupCohomology (shiftUpIter A p) (n + 1) ⟶ Z),
        groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl
            ≫ (res (shiftUpIter A p) H (n + 1) ≫ cor (shiftUpIter A p) H (n + 1)) ≫ h
          = res (shiftUp (shiftUpIter A p)) H n ≫ cor (shiftUp (shiftUpIter A p)) H n
            ≫ groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl ≫
              h :=
      fun {Z} h =>
        (Category.assoc _ _ h).symm.trans ((congrArg (· ≫ h) step).trans
          ((Category.assoc _ _ h).trans (Category.assoc _ _ _)))
    refine (congrArg
      (groupCohomology.δ (shiftUpShortComplex_shortExact (shiftUpIter A p)) n (n + 1) rfl ≫ ·)
      ?_).trans (hB _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ih (n + 1))).trans (Category.assoc _ _ _))

/-- **`cor^H_G ∘ res^G_H = [G:H]`** (blueprint `foundations:cor-res`, first
identity). For an open subgroup `H ⊆ G`, corestriction after restriction is
multiplication by the index `[G:H]` on `Hⁿ(G, A)`. Proved by dimension shifting:
the degree-0 base case `res_comp_cor_zero` propagates to all degrees through the
δ^p-naturality square `resCor_shiftUpIter_δ_naturality`, cancelling the
degree-0-surjective iterated shift `shiftUpIter_δ_G`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — cor∘res = [G:H]
theorem cor_comp_res (A : Rep.{u} k G) (H : Subgroup G) [Fintype (G ⧸ H)] (n : ℕ) :
    res A H n ≫ cor A H n = (H.index) • 𝟙 (groupCohomology A n) := by
  -- The iterated whole-group shift `δ^n : H⁰(G, A_n) → Hⁿ(G, A)` is surjective,
  -- so it suffices to check the identity after precomposing with it.
  have : Epi (shiftUpIter_δ_G A 0 n) := shiftUpIter_δ_G_surjective A n
  -- δ^n-naturality of `res ≫ cor`, at source degree `0`, `p = n`:
  --   `δ^n ≫ (res∘cor)(A) = (res∘cor)(A_n) ≫ δ^n`.
  have nat := resCor_shiftUpIter_δ_naturality A H 0 n
  -- On `H⁰(G, A_n)`, `res∘cor` is already `[G:H] • 𝟙` (degree-0 base case,
  -- `foundations-9-3-1-1`), applied to the shifted module `A_n = shiftUpIter A n`.
  rw [res_comp_cor_zero (shiftUpIter A n) H] at nat
  -- Move the goal from degree `n` to `0 + n` so the epi's codomain matches.
  rw [show n = 0 + n from (Nat.zero_add n).symm]
  -- Cancel the epi `δ^n` on the left, then rewrite via naturality; `[G:H] • 𝟙`
  -- commutes past `δ^n` (`nsmul_comp`/`comp_nsmul`).
  rw [← cancel_epi (shiftUpIter_δ_G A 0 n), nat, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- **Conjugation commutes with corestriction** (blueprint clause (5), `cor`
part). For an open subgroup `H ⊆ G` and `σ : G`, conjugation by `σ` sends `H` to
`σHσ⁻¹ = conjSubgroup H σ`, and corestriction is invariant under it:
`cor^{σHσ⁻¹}_G ∘ σ_* = cor^H_G`. Equivalently, `σ_*` commutes with `cor` where
the conjugation `σ_*` on the target `Hⁿ(G, A)` is the identity (inner
automorphisms act trivially on the cohomology of the ambient group,
`foundations:conj`):

```
Hⁿ(H, A|_H)      --cor^H_G-->    Hⁿ(G, A)
   | σ_*                            ‖ (σ_* = id)
Hⁿ(σHσ⁻¹, A|)    --cor^{σHσ⁻¹}_G--> Hⁿ(G, A)
```

Proof deferred to `foundations-9-1-4-3`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — clause (5): σ_* commutes with cor
theorem conj_cor (A : Rep k G) (H : Subgroup G) (σ : G) [Fintype (G ⧸ H)]
    [Fintype (G ⧸ conjSubgroup H σ)] (n : ℕ) :
    conj A H σ n ≫ cor A (conjSubgroup H σ) n = cor A H n := by
  -- The right-coset bijection `ψ : K \ G ≃ H \ G`, `[x]_K ↦ [σ⁻¹ x]_H`.
  -- (`Kx = σHσ⁻¹ x`, so `σ⁻¹ Kx = H σ⁻¹ x`.)
  let ψ : Quotient (QuotientGroup.rightRel (conjSubgroup H σ)) →
      Quotient (QuotientGroup.rightRel H) :=
    fun q => Quotient.liftOn q
      (fun x => Quotient.mk (QuotientGroup.rightRel H) (σ⁻¹ * x))
      (by
        intro a b hab
        apply Quotient.sound
        have hmem : b * a⁻¹ ∈ conjSubgroup H σ := QuotientGroup.rightRel_apply.mp hab
        rw [conjSubgroup, Subgroup.mem_map] at hmem
        obtain ⟨h, hh, hcp⟩ := hmem
        refine QuotientGroup.rightRel_apply.mpr ?_
        have hcp' : b * a⁻¹ = σ * h * σ⁻¹ := by
          simpa [MulAut.conj_apply] using hcp.symm
        have heq : (σ⁻¹ * b) * (σ⁻¹ * a)⁻¹ = h := by
          calc (σ⁻¹ * b) * (σ⁻¹ * a)⁻¹
              = σ⁻¹ * (b * a⁻¹) * σ := by group
            _ = σ⁻¹ * (σ * h * σ⁻¹) * σ := by rw [hcp']
            _ = h := by group
        rw [heq]; exact hh)
  -- `ψ` on classes is `[x]_K ↦ [σ⁻¹ x]_H` (definitional).
  have hψ : ∀ z : G, ψ (Quotient.mk (QuotientGroup.rightRel (conjSubgroup H σ)) z)
      = Quotient.mk (QuotientGroup.rightRel H) (σ⁻¹ * z) := fun _ => rfl
  -- The pushed transversal of `K \ G`: `rep q = σ · c̄_{ψ q}`.
  let rep : Quotient (QuotientGroup.rightRel (conjSubgroup H σ)) → G :=
    fun q => σ * corRep H (ψ q)
  have hrep : ∀ q, Quotient.mk _ (rep q) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | h z =>
      change Quotient.mk (QuotientGroup.rightRel (conjSubgroup H σ))
          (σ * corRep H (ψ (Quotient.mk _ z))) = Quotient.mk _ z
      rw [hψ z]
      apply Quotient.sound
      refine QuotientGroup.rightRel_apply.mpr ?_
      -- `z * (σ · c̄)⁻¹ ∈ K` where `c̄ = corRep H [σ⁻¹ z]_H`.
      set w := corRep H (Quotient.mk (QuotientGroup.rightRel H) (σ⁻¹ * z)) with hw
      have hspec : Quotient.mk (QuotientGroup.rightRel H) w
          = Quotient.mk _ (σ⁻¹ * z) := corRep_spec H _
      have hmemH : (σ⁻¹ * z) * w⁻¹ ∈ H :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hspec)
      rw [conjSubgroup, Subgroup.mem_map]
      refine ⟨(σ⁻¹ * z) * w⁻¹, hmemH, ?_⟩
      change σ * ((σ⁻¹ * z) * w⁻¹) * σ⁻¹ = z * (σ * w)⁻¹
      group
  -- Coset-stepping compatibility: `ψ [rep q · g]_K = [c̄_{ψ q} · g]_H`.
  have hstepψ : ∀ (q : Quotient (QuotientGroup.rightRel (conjSubgroup H σ))) (g : G),
      ψ (Quotient.mk _ (rep q * g))
        = Quotient.mk (QuotientGroup.rightRel H) (corRep H (ψ q) * g) := by
    intro q g
    rw [hψ]
    congr 1
    change σ⁻¹ * (σ * corRep H (ψ q) * g) = corRep H (ψ q) * g
    group
  -- The running-coset tuples match under `conjHom H σ` and `ψ`.
  have hargs : ∀ (m : ℕ) (q : Quotient (QuotientGroup.rightRel (conjSubgroup H σ))) (τ : Fin m → G),
      (fun i => conjHom H σ (corArgs' rep hrep m q τ i))
        = corArgs H m (ψ q) τ := by
    intro m
    induction m with
    | zero => intro q τ; funext i; exact i.elim0
    | succ m ih =>
      intro q τ
      funext i
      rw [corArgs'_succ rep hrep, corArgs_succ]
      refine Fin.cases ?_ ?_ i
      · -- heads agree (compare in `G`)
        simp only [Fin.cons_zero]
        apply Subtype.ext
        rw [coe_conjHom_apply]
        change σ⁻¹ * (rep q * τ 0 * (rep (Quotient.mk _ (rep q * τ 0)))⁻¹) * σ
            = (corRep H (ψ q) * τ 0 *
                (corRep H (Quotient.mk _ (corRep H (ψ q) * τ 0)))⁻¹ : G)
        rw [show rep (Quotient.mk _ (rep q * τ 0))
              = σ * corRep H (ψ (Quotient.mk _ (rep q * τ 0))) from rfl, hstepψ q (τ 0)]
        change σ⁻¹ * (σ * corRep H (ψ q) * τ 0 *
              (σ * corRep H (Quotient.mk _ (corRep H (ψ q) * τ 0)))⁻¹) * σ = _
        group
      · intro i'
        simp only [Fin.cons_succ]
        rw [show Quotient.mk (QuotientGroup.rightRel H) (corRep H (ψ q) * τ 0)
              = ψ (Quotient.mk _ (rep q * τ 0)) from (hstepψ q (τ 0)).symm]
        exact congrFun (ih (Quotient.mk _ (rep q * τ 0)) (fun i => τ i.succ)) i'
  -- The coset bijection as an `Equiv`, used to reindex the corestriction sum.
  let ψe : Quotient (QuotientGroup.rightRel (conjSubgroup H σ)) ≃
      Quotient (QuotientGroup.rightRel H) :=
    { toFun := ψ
      invFun := fun w => Quotient.mk (QuotientGroup.rightRel (conjSubgroup H σ)) (σ * corRep H w)
      left_inv := fun q => hrep q
      right_inv := fun w => by
        change ψ (Quotient.mk _ (σ * corRep H w)) = w
        rw [hψ, show σ⁻¹ * (σ * corRep H w) = corRep H w from by group]
        exact corRep_spec H w }
  -- The cochain-level identity: `σ_*` followed by corestriction over the pushed
  -- transversal of `K \ G` is literally corestriction over `H \ G` (the `σ`
  -- cancels). This is the blueprint's "visible on cochains".
  have hcochain :
      groupCohomology.cochainsMap (conjHom H σ) (conjCoeff A H σ) ≫ corCochainMap' A rep hrep
        = corCochainMap A H := by
    ext m : 1
    apply ModuleCat.hom_ext
    ext y τ
    change (corCochain' A rep hrep m).hom
          (fun κ => (conjCoeff A H σ).hom (y (fun i => conjHom H σ (κ i)))) τ
        = (corCochain A H m).hom y τ
    rw [corCochain_hom_apply]
    change (Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel (conjSubgroup H σ)) =>
          A.ρ (rep q)⁻¹
            ((conjCoeff A H σ).hom (y (fun i => conjHom H σ (corArgs' rep hrep m q τ i)))))
        = Finset.univ.sum fun c : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (corRep H c)⁻¹ (y (corArgs H m c τ))
    have step : ∀ q : Quotient (QuotientGroup.rightRel (conjSubgroup H σ)),
        A.ρ (rep q)⁻¹
            ((conjCoeff A H σ).hom (y (fun i => conjHom H σ (corArgs' rep hrep m q τ i))))
          = A.ρ (corRep H (ψ q))⁻¹ (y (corArgs H m (ψ q) τ)) := by
      intro q
      rw [show (fun i => conjHom H σ (corArgs' rep hrep m q τ i)) = corArgs H m (ψ q) τ from
          hargs m q τ,
        show (conjCoeff A H σ).hom (y (corArgs H m (ψ q) τ))
            = A.ρ σ (y (corArgs H m (ψ q) τ)) from by
          simp only [conjCoeff, LinearMap.intertwiningMap_of_isIntertwiningMap]; rfl,
        ← Module.End.mul_apply, ← map_mul,
        show (rep q)⁻¹ * σ = (corRep H (ψ q))⁻¹ from by
          change (σ * corRep H (ψ q))⁻¹ * σ = (corRep H (ψ q))⁻¹; group]
    rw [Finset.sum_congr rfl fun q _ => step q]
    exact Fintype.sum_equiv ψe
      (fun q => A.ρ (corRep H (ψe q))⁻¹ (y (corArgs H m (ψe q) τ)))
      (fun c => A.ρ (corRep H c)⁻¹ (y (corArgs H m c τ))) (fun _ => rfl)
  -- Assemble: rewrite `cor` over `K` via transversal independence, fuse the two
  -- `homologyMap`s, apply `hcochain`, and `cor A H n` is `homologyMap (corCochainMap A H) n`.
  rw [show cor A (conjSubgroup H σ) n
        = HomologicalComplex.homologyMap (corCochainMap' A rep hrep) n from
      (homologyMap_corCochainMap' A rep hrep n).symm]
  change HomologicalComplex.homologyMap
        (groupCohomology.cochainsMap (conjHom H σ) (conjCoeff A H σ)) n
      ≫ HomologicalComplex.homologyMap (corCochainMap' A rep hrep) n = cor A H n
  rw [← HomologicalComplex.homologyMap_comp, hcochain]
  rfl

/-! ### Clause (4): `inf∘cor = cor∘inf`

For a closed normal `V ◁ G` with `V ⊆ U ⊆ G` and `U` **open**,
`inf^{G/V}_G ∘ cor^{U/V}_{G/V} = cor^U_G ∘ inf^{U/V}_U`.

The two composites have *different* source objects:

* LHS `cor^{U/V}_{G/V}` starts at `Hⁿ(U/V, (A^V)|_{U/V})`, i.e.
  `groupCohomology (Rep.res (quotOfQuot V U).subtype (A^V)) n`, where `U/V ⊆ G/V` is the
  subgroup `quotOfQuot V U = U.map (mk' V)`;
* RHS `inf^{U/V}_U` starts at `Hⁿ(U/V, (A|_U)^V)`, i.e.
  `groupCohomology ((A|_U).quotientToInvariants (V.subgroupOf U)) n`, where `U/V` is the
  *abstract* quotient `U ⧸ V.subgroupOf U`.

These two are identified by exactly the same data used for clause (3) `inf∘res`:
the group iso `quotEquivQuotOfQuot V U : U ⧸ V.subgroupOf U ≃* quotOfQuot V U` and
the coefficient Rep iso `resInfCoeffIso A V U hVU : (A^V)|_{U/V} ≅ (A|_U)^V` (both
from `CFT/Foundations/ChangeOfGroup.lean`, the corestriction analogues of
`QuotientGroup.quotientQuotientEquivQuotient` / `infTransCoeffIso`). We reuse them here rather than
rebuilding
(the task's requested isos are precisely these two). The transport cohomology
isomorphism
`groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom (resInfCoeffIso A V U hVU).hom n`
carries the LHS source object to the RHS source object, and the clause is stated
by transporting the LHS along it. -/

/-! ### Coset compatibility for clause (4): `U \ G ≃ (U/V) \ (G/V)` under `mk' V`

Auxiliary lemma (a) for the cochain-level clause (4) proof (`inf_cor_cochain`,
discharged in `foundations-9-1-4-4-1-1-3`). For a closed normal `V ◁ G` with
`V ≤ U`, write `Q := quotOfQuot V U = U.map (mk' V) ⊆ G/V`. Because `V ≤ U`, the
quotient map `mk' V : G → G/V` induces a bijection between the right-coset spaces
`U \ G` (`Quotient (rightRel U)`) and `Q \ (G/V)` (`Quotient (rightRel Q)`); the
`V`-collapse does not merge distinct `U`-right-cosets. On top of it we record the
`corRep` compatibility used to cancel the `A.ρ(corRep …)⁻¹` factors in the two
norm sums. -/

section InfCorCoset

variable (V U : Subgroup G) [V.Normal]

/-- The preimage of `Q = quotOfQuot V U` under `mk' V` is `U` (uses `V ≤ U`):
`(U.map (mk' V)).comap (mk' V) = U ⊔ ker (mk' V) = U ⊔ V = U`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — coset support
theorem comap_quotOfQuot (hVU : V ≤ U) :
    (quotOfQuot V U).comap (QuotientGroup.mk' V) = U := by
  rw [quotOfQuot, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hVU]

/-- Forward well-definedness: `mk' V` sends `rightRel U`-related elements to
`rightRel Q`-related elements (`Q = quotOfQuot V U`). -/
theorem cosetEquiv_fwd_rel (x y : G) (h : QuotientGroup.rightRel U x y) :
    QuotientGroup.rightRel (quotOfQuot V U)
      (QuotientGroup.mk' V x) (QuotientGroup.mk' V y) := by
  rw [QuotientGroup.rightRel_apply] at h ⊢
  have hmk : (QuotientGroup.mk' V y) * (QuotientGroup.mk' V x)⁻¹
      = QuotientGroup.mk' V (y * x⁻¹) := by rw [map_mul, map_inv]
  rw [hmk]
  exact Subgroup.mem_map_of_mem _ h

/-- The inner map `G/V → U \ G`, `↑g ↦ ⟦g⟧_U`; well defined because `V ≤ U`
and `V` is normal (so `V`-classes are contained in `U`-right-cosets). -/
noncomputable def cosetInvAux (hVU : V ≤ U) :
    G ⧸ V → Quotient (QuotientGroup.rightRel U) :=
  Quotient.lift (fun g => Quotient.mk (QuotientGroup.rightRel U) g) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ V := QuotientGroup.leftRel_apply.mp hab
    have hrw : b * a⁻¹ = a * (a⁻¹ * b) * a⁻¹ := by group
    have hbaU : b * a⁻¹ ∈ U := by
      rw [hrw]; exact hVU ((‹V.Normal›).conj_mem _ hab' a)
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hbaU))

/-- The inverse coset map `Q \ (G/V) → U \ G` (`Q = quotOfQuot V U`). -/
noncomputable def cosetInv (hVU : V ≤ U) :
    Quotient (QuotientGroup.rightRel (quotOfQuot V U)) →
      Quotient (QuotientGroup.rightRel U) :=
  Quotient.lift (cosetInvAux V U hVU) (by
    intro x y hxy
    revert hxy
    refine QuotientGroup.induction_on x fun a => ?_
    refine QuotientGroup.induction_on y fun b => ?_
    intro hxy
    change Quotient.mk (QuotientGroup.rightRel U) a
        = Quotient.mk (QuotientGroup.rightRel U) b
    have hmk : (QuotientGroup.mk' V) (b * a⁻¹) ∈ quotOfQuot V U := by
      simpa [map_mul, map_inv, QuotientGroup.mk'_apply] using
        QuotientGroup.rightRel_apply.mp hxy
    have hbaU : b * a⁻¹ ∈ U := by
      have := Subgroup.mem_comap.mpr hmk
      rwa [comap_quotOfQuot V U hVU] at this
    exact Quotient.sound (QuotientGroup.rightRel_apply.mpr hbaU))

/-- The right-coset bijection `U \ G ≃ Q \ (G/V)` (`Q = quotOfQuot V U`) induced
by `mk' V`, valid because `V ≤ U` (aux lemma (a), item 1). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — coset bijection
noncomputable def cosetEquiv (hVU : V ≤ U) :
    Quotient (QuotientGroup.rightRel U) ≃
      Quotient (QuotientGroup.rightRel (quotOfQuot V U)) where
  toFun := Quotient.map (QuotientGroup.mk' V) (cosetEquiv_fwd_rel V U)
  invFun := cosetInv V U hVU
  left_inv := by
    rintro ⟨g⟩
    change cosetInv V U hVU (Quotient.map (QuotientGroup.mk' V)
        (cosetEquiv_fwd_rel V U) (Quotient.mk _ g)) = Quotient.mk _ g
    rw [Quotient.map_mk]
    rfl
  right_inv := by
    rintro ⟨x⟩
    refine QuotientGroup.induction_on x fun a => ?_
    change Quotient.map (QuotientGroup.mk' V) (cosetEquiv_fwd_rel V U)
        (cosetInv V U hVU (Quotient.mk _ (QuotientGroup.mk' V a)))
      = Quotient.mk _ (QuotientGroup.mk' V a)
    rfl

/-- Computation of `cosetEquiv` on a class. -/
theorem cosetEquiv_mk (hVU : V ≤ U) (g : G) :
    cosetEquiv V U hVU (Quotient.mk _ g)
      = Quotient.mk _ (QuotientGroup.mk' V g) := rfl

/-- **`corRep` compatibility** (aux lemma (a), item 2). For a right coset
`c : U \ G`, the image `mk' V (corRep U c)` and `corRep Q (cosetEquiv c)`
represent the same right coset of `Q = quotOfQuot V U`, i.e. differ by a
`Q`-element. Stated in the form used to cancel the `A.ρ(corRep …)⁻¹` factors
(parallel to `corRep_mul_mem` / the `heqg` trick in `corNormRaw_mem_invariants`). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — corRep compat
theorem corRep_quotOfQuot_mem (hVU : V ≤ U) (c : Quotient (QuotientGroup.rightRel U)) :
    (QuotientGroup.mk' V (corRep U c))
        * (corRep (quotOfQuot V U) (cosetEquiv V U hVU c))⁻¹
      ∈ quotOfQuot V U := by
  have h1 : cosetEquiv V U hVU c
      = Quotient.mk _ (QuotientGroup.mk' V (corRep U c)) := by
    conv_lhs => rw [← corRep_spec U c]
    exact cosetEquiv_mk V U hVU (corRep U c)
  have h2 : Quotient.mk (QuotientGroup.rightRel (quotOfQuot V U))
        (corRep (quotOfQuot V U) (cosetEquiv V U hVU c))
      = Quotient.mk _ (QuotientGroup.mk' V (corRep U c)) := by
    rw [corRep_spec]; exact h1
  exact QuotientGroup.rightRel_apply.mp (Quotient.exact h2)

end InfCorCoset

section InfCor

variable (A : Rep k G) (V U : Subgroup G) [V.Normal] (hVU : V ≤ U) [Fintype (G ⧸ U)]

/-- The normal subgroup `V.subgroupOf U ◁ U`, needed to form the source group
`U ⧸ V.subgroupOf U` of `inf^{U/V}_U`. -/
local instance : (V.subgroupOf U).Normal := (inferInstance : V.Normal).subgroupOf U

/-- `(G⧸V) ⧸ (U/V)` is finite when `U` is open (`[Fintype (G ⧸ U)]`): its index
divides `U.index` since `mk' V` is surjective (`Subgroup.index_map_dvd`), and
`U.index ≠ 0`. This is what makes `cor^{U/V}_{G/V}` defined; it is *derived* from
`U` open rather than assumed separately (adding it as an extra hypothesis would
weaken the statement). -/
noncomputable local instance instFintypeQuotQuotOfQuot :
    Fintype ((G ⧸ V) ⧸ quotOfQuot V U) := by
  apply Subgroup.fintypeOfIndexNeZero
  have hdvd : (quotOfQuot V U).index ∣ U.index :=
    U.index_map_dvd (QuotientGroup.mk'_surjective V)
  have hUne : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact fun h0 => hUne (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))

/-! ### Building block (2): coset-reindexing of `cor` under `mk' V` on cohomology

This is `foundations-9-1-4-4-1-1-4-2`.  It ports the profinite worked template
`CFT/ProfiniteCohomology/CorestrictionLimit.lean` (`corCochainMap_comp_inflation`
+ `cor_comp_inflation`) to the Foundations setting under the naming
correspondence `profinite(H,U) ↔ foundations(U,V)` (Foundations may not import
ProfiniteCohomology — wrong DAG direction — so we port, not import).

The cochain-level statement `infCorCochainMap_comp_inf` compares the two
coset-transfer cochain maps built from *compatible* transversals (`rep` on
`U \ G`, and the induced `infCorRepBar` on `Q \ (G/V)`), so that the
`w`-corrections of `corRep_quotOfQuot_mem` vanish; the two norm sums are matched
coset-by-coset along `cosetEquiv`.  The cohomology-level corollary
`cor_comp_inf` follows via the transversal-independence tool
`homologyMap_corCochainMap'` (`foundations-9-1-4-4-1-1-4-1`). -/

-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — cor commutes with inf
/-- Local restatement of `groupCohomology.cochainsMap` acting on a cochain
(mirrors the profinite local lemma of the same name). -/
private theorem cochainsMap_hom_apply {H₁ : Type u} [Group H₁]
    {A' : Rep k H₁} {B' : Rep k G} (f : G →* H₁) (φ : Rep.res f A' ⟶ B') (m : ℕ)
    (x : (Fin m → H₁) → A') (g : Fin m → G) :
    ((groupCohomology.cochainsMap f φ).f m).hom x g = φ.hom (x (fun t => f (g t))) := by
  rw [groupCohomology.cochainsMap_f_hom]; rfl

-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — corCochainMap' on a cochain
/-- Local restatement of `corCochainMap'` acting on a cochain. -/
private theorem corCochainMap'_hom_apply (A : Rep k G) {H : Subgroup G} [Fintype (G ⧸ H)]
    (rep : Quotient (QuotientGroup.rightRel H) → G) (hrep : ∀ q, Quotient.mk _ (rep q) = q)
    (m : ℕ) (y : (Fin m → H) → (Rep.res H.subtype A)) (σ : Fin m → G) :
    ((corCochainMap' A rep hrep).f m).hom y σ
      = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel H) =>
          A.ρ (rep q)⁻¹ (y (corArgs' rep hrep m q σ)) := rfl

include hVU in
omit [V.Normal] [Fintype (G ⧸ U)] in
/-- The inclusion `(A|_U)^V ⊆ A^V` inside `A` (needs `V ≤ U`). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — A^V common to both layers
theorem invariants_subgroupOf_le :
    Representation.invariants ((Rep.res U.subtype A).ρ.comp (V.subgroupOf U).subtype)
      ≤ Representation.invariants (A.ρ.comp V.subtype) :=
  fun y hy => mem_invariants_V_of_mem_invariants_subgroupOf A V U hVU ⟨y, hy⟩

include hVU in
/-- Coefficient identification for building block (2) (analog of profinite
`corLayerCoeff`): the `↥Q`-equivariant inclusion `(A|_U)^V ↪ A^V` transported
along `(quotEquivQuotOfQuot V U).symm`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — coefficient map
noncomputable def infCorCoeff :
    Rep.res (quotEquivQuotOfQuot V U).symm.toMonoidHom
        ((Rep.res U.subtype A).quotientToInvariants (V.subgroupOf U)) ⟶
      Rep.res (quotOfQuot V U).subtype (A.quotientToInvariants V) :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_subgroupOf_le A V U hVU), fun g => by
    have key : ∀ k : U ⧸ V.subgroupOf U,
        (Rep.res (quotOfQuot V U).subtype (A.quotientToInvariants V)).ρ (quotEquivQuotOfQuot V U k)
            ∘ₗ (Submodule.inclusion (invariants_subgroupOf_le A V U hVU))
          = (Submodule.inclusion (invariants_subgroupOf_le A V U hVU))
            ∘ₗ ((Rep.res U.subtype A).quotientToInvariants (V.subgroupOf U)).ρ k := by
      intro k
      refine QuotientGroup.induction_on k ?_
      intro u
      ext a
      rfl
    have := key ((quotEquivQuotOfQuot V U).symm g)
    simpa using this.symm⟩

include hVU in
/-- The section of `Q \ (G/V)` induced from a section `rep` of `U \ G`, via the
coset bijection `cosetEquiv` (analog of profinite `repBar`). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — induced compatible section
noncomputable def infCorRepBar (rep : Quotient (QuotientGroup.rightRel U) → G)
    (q : Quotient (QuotientGroup.rightRel (quotOfQuot V U))) : G ⧸ V :=
  QuotientGroup.mk' V (rep ((cosetEquiv V U hVU).symm q))

include hVU in
omit [Fintype (G ⧸ U)] in
/-- `infCorRepBar` is a section of `Q \ (G/V)`. -/
theorem infCorHrepBar (rep : Quotient (QuotientGroup.rightRel U) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q)
    (q : Quotient (QuotientGroup.rightRel (quotOfQuot V U))) :
    Quotient.mk _ (infCorRepBar V U hVU rep q) = q := by
  unfold infCorRepBar
  rw [← cosetEquiv_mk V U hVU, hrep, Equiv.apply_symm_apply]

include hVU in
omit [Fintype (G ⧸ U)] in
/-- **Running-coset compatibility** (analog of profinite `corArgs'_repBar_eq`):
under `mk' V`, the running-coset tuple for `rep` maps to that for `infCorRepBar`
along `cosetEquiv`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — running-coset
-- tuples under mk' V
theorem infCorArgs_eq (rep : Quotient (QuotientGroup.rightRel U) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) (m : ℕ)
    (q : Quotient (QuotientGroup.rightRel U)) (τ : Fin m → G) (i : Fin m) :
    corArgs' (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep) m
        (cosetEquiv V U hVU q) (fun s => QuotientGroup.mk' V (τ s)) i
      = quotEquivQuotOfQuot V U
          (QuotientGroup.mk' (V.subgroupOf U) (corArgs' rep hrep m q τ i)) := by
  apply Subtype.ext
  have hval := corArgs'_map (QuotientGroup.mk' V) rep hrep
      (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep) (cosetEquiv V U hVU)
      (fun g => cosetEquiv_mk V U hVU g)
      (fun q' => by unfold infCorRepBar; rw [Equiv.symm_apply_apply]) m q τ i
  rw [hval]
  simp only [quotEquivQuotOfQuot_coe_mk, QuotientGroup.mk'_apply]

include hVU in
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default (measured by full-module rebuild).
/-- **Cochain-level crux for building block (2)** (analog of profinite
`corCochainMap_comp_inflation`): the coset-transfer cochain map over `U` (with
coefficients pushed along `mk' V`) commutes with the coset-transfer cochain map
over `Q = quotOfQuot V U`, for a section `rep` of `U \ G` and the induced
compatible section `infCorRepBar`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — cor∘inf cochain crux
theorem infCorCochainMap_comp_inf (rep : Quotient (QuotientGroup.rightRel U) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) :
    groupCohomology.cochainsMap (QuotientGroup.mk' (V.subgroupOf U))
          (Rep.ofHom ((Rep.res U.subtype A).ρ.quotientToInvariants_lift (V.subgroupOf U)))
        ≫ corCochainMap' A rep hrep
      = (groupCohomology.cochainsMap (quotEquivQuotOfQuot V U).symm.toMonoidHom
              (infCorCoeff A V U hVU)
            ≫ corCochainMap' (A.quotientToInvariants V)
                (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep))
          ≫ groupCohomology.cochainsMap (QuotientGroup.mk' V)
              (Rep.ofHom (A.ρ.quotientToInvariants_lift V)) := by
  set fG : Rep.res (QuotientGroup.mk' V) (A.quotientToInvariants V) ⟶ A :=
    Rep.ofHom (A.ρ.quotientToInvariants_lift V) with hfG
  set fH : Rep.res (QuotientGroup.mk' (V.subgroupOf U))
        ((Rep.res U.subtype A).quotientToInvariants (V.subgroupOf U)) ⟶ Rep.res U.subtype A :=
    Rep.ofHom ((Rep.res U.subtype A).ρ.quotientToInvariants_lift (V.subgroupOf U)) with hfH
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  ext y σ
  have hrepbar : ∀ q' : Quotient (QuotientGroup.rightRel U),
      infCorRepBar V U hVU rep (cosetEquiv V U hVU q') = QuotientGroup.mk' V (rep q') := by
    intro q'; unfold infCorRepBar; rw [Equiv.symm_apply_apply]
  have lhs :
      ((groupCohomology.cochainsMap (QuotientGroup.mk' (V.subgroupOf U)) fH
            ≫ corCochainMap' A rep hrep).f m).hom y σ
        = Finset.univ.sum fun q : Quotient (QuotientGroup.rightRel U) =>
            A.ρ (rep q)⁻¹ (fH.hom (y (fun t => QuotientGroup.mk' (V.subgroupOf U)
              (corArgs' rep hrep m q σ t)))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      corCochainMap'_hom_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cochainsMap_hom_apply]
  have rhs :
      ((((groupCohomology.cochainsMap (quotEquivQuotOfQuot V U).symm.toMonoidHom
              (infCorCoeff A V U hVU)
              ≫ corCochainMap' (A.quotientToInvariants V)
                  (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep))
            ≫ groupCohomology.cochainsMap (QuotientGroup.mk' V) fG).f m).hom y σ)
        = fG.hom (Finset.univ.sum
            fun qb : Quotient (QuotientGroup.rightRel (quotOfQuot V U)) =>
            (A.quotientToInvariants V).ρ (infCorRepBar V U hVU rep qb)⁻¹
              ((infCorCoeff A V U hVU).hom (y (fun t => (quotEquivQuotOfQuot V U).symm
                (corArgs' (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep) m qb
                  (fun s => QuotientGroup.mk' V (σ s)) t))))) := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, cochainsMap_hom_apply,
      corCochainMap'_hom_apply]
    congr 1
  rw [lhs, rhs, map_sum]
  refine Fintype.sum_equiv (cosetEquiv V U hVU) _ _ (fun q => ?_)
  have hequiv : ∀ (w : A.quotientToInvariants V),
      fG.hom ((A.quotientToInvariants V).ρ (infCorRepBar V U hVU rep (cosetEquiv V U hVU q))⁻¹ w)
        = A.ρ (rep q)⁻¹ (fG.hom w) := by
    intro w
    rw [hrepbar, ← map_inv]
    exact hom_comm_apply fG ((rep q)⁻¹) w
  have harg : (fun t => (quotEquivQuotOfQuot V U).symm
        (corArgs' (infCorRepBar V U hVU rep) (infCorHrepBar V U hVU rep hrep) m
          (cosetEquiv V U hVU q) (fun s => QuotientGroup.mk' V (σ s)) t))
      = fun t => QuotientGroup.mk' (V.subgroupOf U) (corArgs' rep hrep m q σ t) := by
    funext t
    rw [infCorArgs_eq, MulEquiv.symm_apply_apply]
  have hval : ∀ (v : (Rep.res U.subtype A).quotientToInvariants (V.subgroupOf U)),
      fG.hom ((infCorCoeff A V U hVU).hom v) = fH.hom v := fun _ => rfl
  rw [hequiv, harg, hval]

include hVU in
set_option backward.isDefEq.respectTransparency false in
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default; only the transparency toggle (out of scope) is retained.
/-- **Building block (2): coset-reindexing of `cor` under `mk' V` on cohomology.**
The cohomology-level crux behind clause (4): the corestriction over `U` (with
coefficients pushed along `mk' V`) agrees with the corestriction over
`Q = quotOfQuot V U`.  Assembled from the cochain identity
`infCorCochainMap_comp_inf` via the transversal-independence tool
`homologyMap_corCochainMap'` (`foundations-9-1-4-4-1-1-4-1`).  For the final
`inf_cor` (`foundations-9-1-4-4-1-1-4-3`), instantiate `rep := corRep U`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — cor commutes
-- with inf (cohomology)
theorem cor_comp_inf (rep : Quotient (QuotientGroup.rightRel U) → G)
    (hrep : ∀ q, Quotient.mk _ (rep q) = q) (n : ℕ) :
    (groupCohomology.map (quotEquivQuotOfQuot V U).symm.toMonoidHom (infCorCoeff A V U hVU) n
          ≫ cor (A.quotientToInvariants V) (quotOfQuot V U) n)
        ≫ inf A V n
      = inf (Rep.res U.subtype A) (V.subgroupOf U) n
          ≫ cor A U n := by
  rw [← homologyMap_corCochainMap' (A.quotientToInvariants V) (infCorRepBar V U hVU rep)
        (infCorHrepBar V U hVU rep hrep) n,
      ← homologyMap_corCochainMap' A rep hrep n]
  rw [inf, inf]
  unfold groupCohomology.map
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun c => HomologicalComplex.homologyMap c n)
    (infCorCochainMap_comp_inf A V U hVU rep hrep).symm

/-! **Why there is no strict cochain-level clause (4).**

A previous scaffold factored `inf_cor` through a lemma `inf_cor_cochain`, an
*equality of cochain-complex morphisms*

```
cochainsMap e (resInfCoeffIso).hom ≫ cochainsMap (mk' (V.subgroupOf U)) … ≫ corCochainMap A U
  = corCochainMap (A^V) (quotOfQuot V U) ≫ cochainsMap (mk' V) …
```

from which `inf_cor` was to follow by `homologyMap` functoriality.  **That
cochain identity is FALSE** and has therefore been removed.

Reason: `corCochain` uses a FIXED right-coset transversal `corRep`
(`Quotient.out`, normalised at the identity coset).  In the equation the two
sides use `corRep U` on `U \ G` and `corRep (quotOfQuot V U)` on
`(quotOfQuot V U) \ (G/V)` — two *independent* `Quotient.out` choices on distinct
quotient types.  Under the coset bijection `cosetEquiv` (valid because `V ≤ U`)
the running representatives differ by a nontrivial `quotOfQuot V U`-correction
`w_q` (this is exactly the content of the proved lemma `corRep_quotOfQuot_mem`),
and propagating `w_q` through the running-coset recursion of `corArgs` makes the
two argument tuples DIFFER per coordinate.  Since a cochain-complex morphism
equality must hold for *every* inhomogeneous cochain `z`, the two linear-in-`z`
maps are unequal (take `z` supported on a single tuple value; e.g. `G = ℤ`,
`V = ⊥`, `U = 2ℤ`, where `w ≠ 1` on the non-identity coset).

Clause (4) is only true at the level of COHOMOLOGY: the two transversals give
cor-cochain-maps that are chain-HOMOTOPIC, not equal (transversal independence of
corestriction, clean on homogeneous/equivariant cochains).  So `inf_cor` must be
proved directly on cohomology; the `homologyMap`-functoriality shortcut through a
strict cochain identity cannot be used.  The honest homology-level proof is split
into `foundations-9-1-4-4-1-1-4-1` (transversal independence of `cor` on
cohomology), `foundations-9-1-4-4-1-1-4-2` (coset-reindexing of `cor` under
`mk' V` on cohomology) and `foundations-9-1-4-4-1-1-4-3` (assembly). -/

include hVU in
omit [Fintype (G ⧸ U)] in
/-- The forward transport iso `map (quotEquivQuotOfQuot V U) (resInfCoeffIso).hom`
and the inverse transport iso `map (quotEquivQuotOfQuot V U).symm (infCorCoeff)`
used in building block (2) are mutually inverse: their composite is the identity.
Both are induced by mutually inverse group isos and by coefficient morphisms that
are the identity on underlying vectors, so `groupCohomology.map` functoriality
(`map_comp` + `map_id`) collapses the composite. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — transport isos are inverse
theorem inf_cor_transport_id (n : ℕ) :
    groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom
          (resInfCoeffIso A V U hVU).hom n
        ≫ groupCohomology.map (quotEquivQuotOfQuot V U).symm.toMonoidHom
            (infCorCoeff A V U hVU) n
      = 𝟙 _ := by
  rw [← groupCohomology.map_comp]
  rw [groupCohomology.map_congr
      (show ((quotEquivQuotOfQuot V U).toMonoidHom.comp
            (quotEquivQuotOfQuot V U).symm.toMonoidHom) = MonoidHom.id _ by
          ext x; simp) (φ := _) (ψ := (𝟙 _)) (by ext x; rfl) n]
  exact groupCohomology.map_id _

include hVU in
/-- **Clause (4): inflation commutes with corestriction.**
For a closed normal `V ◁ G` with `V ⊆ U ⊆ G` and `U` open,
`inf^{G/V}_G ∘ cor^{U/V}_{G/V} = cor^U_G ∘ inf^{U/V}_U`.

The RHS source `Hⁿ(U ⧸ V.subgroupOf U, (A|_U)^V)` and the LHS source
`Hⁿ(quotOfQuot V U, (A^V)|_{U/V})` are identified by the transport cohomology iso
`groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom (resInfCoeffIso A V U hVU).hom n`
(the group iso `quotEquivQuotOfQuot` and coefficient iso `resInfCoeffIso` of
`ChangeOfGroup.lean`, reused — the same identifications as clause (3) `inf∘res`).
The equation transports the LHS composite `cor^{U/V}_{G/V} ≫ inf^{G/V}_G` along it
to match the RHS `inf^{U/V}_U ≫ cor^U_G`. This holds only on cohomology (a strict
cochain identity is false — see the note above); proof deferred to
`foundations-9-1-4-4-1-1-4-3`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (4) — inf ∘ cor = cor ∘ inf
theorem inf_cor (n : ℕ) :
    groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom
          (resInfCoeffIso A V U hVU).hom n
        ≫ inf (Rep.res U.subtype A) (V.subgroupOf U) n
        ≫ cor A U n
      = cor (A.quotientToInvariants V) (quotOfQuot V U) n ≫ inf A V n := by
  -- Proved on COHOMOLOGY (a strict cochain-level identity is false — see the
  -- note above): transversal independence of `cor` + coset-reindexing under
  -- `mk' V`, assembled in `foundations-9-1-4-4-1-1-4-3`.
  have hcomp := cor_comp_inf A V U hVU (corRep U) (corRep_spec U) n
  have hMN := inf_cor_transport_id A V U hVU n
  rw [← hcomp, Category.assoc, ← Category.assoc
        (groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom
          (resInfCoeffIso A V U hVU).hom n),
      hMN, Category.id_comp]

end InfCor

/-! ## Compatibility of inflation with restriction (`foundations:change-compat` (3))

Clause (3) of `foundations:change-compat` (blueprint.tex line 1023): for a closed
normal `V ◁ G` and `V ⊆ U ⊆ G`,

```
inf^{U/V}_U ∘ res^{G/V}_{U/V} = res^G_U ∘ inf^{G/V}_G.
```

The left-hand side lives on a mismatched pair of types — the target group of
`res^{G/V}_{U/V}` is the subgroup `U/V = quotOfQuot V U ⊆ G/V`, while the source
group of `inf^{U/V}_U` is the abstract quotient `U ⧸ V.subgroupOf U` — so the two
factors are bridged by the cohomology isomorphism induced by the group iso
`quotEquivQuotOfQuot` and the coefficient Rep iso `resInfCoeffIso`
(`foundations-9-1-1-1-1`). Once matched, the identity is visible on cochains
(blueprint proof) and closes by bifunctoriality of `groupCohomology.map`. -/

section ResInf

variable (A : Rep k G) (V U : Subgroup G) [V.Normal] (hVU : V ≤ U)

/-- The normal subgroup `V.subgroupOf U ◁ U`, needed to form the source group
`U ⧸ V.subgroupOf U` of `inf^{U/V}_U`. -/
local instance : (V.subgroupOf U).Normal := (inferInstance : V.Normal).subgroupOf U

-- The folded `groupCohomology.map` coefficient morphisms carry the nested
-- `res`/`quotientToInvariants` layers of `resInfCoeffIso`, so defeq/instance
-- search in the final `groupCohomology.map_congr` step is heavy; raise the heartbeat limits.
-- see the comment above: heavy defeq/instance search in the final matching step.
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default; only the synthInstance override (out of scope) is retained.
/-- **Inflation commutes with restriction** (blueprint clause (3)).
For a closed normal `V ◁ G` and `V ⊆ U ⊆ G`,
`inf^{U/V}_U ∘ res^{G/V}_{U/V} = res^G_U ∘ inf^{G/V}_G`.

The left-hand composite is `res^{G/V}_{U/V}` followed by the cohomology iso
`groupCohomology.map` induced by the group iso `quotEquivQuotOfQuot V U` and the
coefficient Rep iso `resInfCoeffIso A V U hVU` (which identify the target of
`res^{G/V}_{U/V}` — cohomology over `U/V = quotOfQuot V U` with coefficients
`(A^V)|_{U/V}` — with the source of `inf^{U/V}_U` — cohomology over
`U ⧸ V.subgroupOf U` with coefficients `(A|_U)^V`), followed by `inf^{U/V}_U`.

Visible on cochains (blueprint proof): folding both composites through
`groupCohomology.map_comp`, each side is the map induced by the pair
`((mk' V) ∘ U.subtype : U →* G/V, A^V ↪ A|_U)` (identity on underlying vectors),
using the quotient-map compatibility `quotEquivQuotOfQuot_comp`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (3) — inf ∘ res = res ∘ inf
theorem inf_res (n : ℕ) :
    res (A.quotientToInvariants V) (quotOfQuot V U) n
        ≫ groupCohomology.map (quotEquivQuotOfQuot V U).toMonoidHom
            (resInfCoeffIso A V U hVU).hom n
        ≫ inf (Rep.res U.subtype A) (V.subgroupOf U) n
      = inf A V n ≫ res A U n := by
  rw [res, inf, inf, res, ← groupCohomology.map_comp, ← groupCohomology.map_comp,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext u
    simp only [MonoidHom.coe_comp, Function.comp_apply]
    exact congrFun (congrArg (fun f : U →* G ⧸ V => (f : U → G ⧸ V))
      (quotEquivQuotOfQuot_comp V U)) u
  · ext x; rfl

end ResInf

/-! ## Triviality of the conjugation action for a normal subgroup (`foundations:conj`)

The triviality half of blueprint `foundations:conj` (Prop. 1.18, tex line 795;
proof at tex line 816): if `H ⊴ G` is closed and normal then `H` acts *trivially*
on `Hⁿ(H, A)` for a `G`-module `A`, so `Hⁿ(H, A)` becomes a `G/H`-module; in
particular (case `H = G`) `σ_* = id` on `Hⁿ(G, A)` for every `σ ∈ G`.

For a normal `H`, the conjugate `σHσ⁻¹` equals `H` (`conjSubgroup_eq_self`), so
conjugation `σ_* = conj A H σ n` is an *endomorphism* of `Hⁿ(H, A|_H)` up to the
transport `eqToHom (conjSubgroup_eq_self …)`. The blueprint proves it is the
identity for `τ ∈ H` by dimension shifting: degree `0` is direct (`τ · a = a`
for `a ∈ (A|_H)^H`), and `n > 0` follows through the commuting square
`δᵖ ∘ τ_* = τ_* ∘ δᵖ` (`conj_shiftUpIter_δ_naturality`) together with the
surjectivity/iso of the iterated shift `shiftUpIter_δ` (`foundations:dim-shift`).

The proofs are split into children: `foundations-7-1-2-1` (degree 0),
`foundations-7-1-2-2` (all degrees via dimension shifting) and
`foundations-7-1-2-3` (the `G/H`-module structure). The `n > 0` proof consumes
the *statement* of `conj_shiftUpIter_δ_naturality`, whose own proof is deferred
to `foundations-6-5-3`. -/

section ConjTriviality

variable (A : Rep k G) (H : Subgroup G) [H.Normal]

/-- For a normal subgroup `H ⊴ G` and any `σ ∈ G`, the conjugate `σHσ⁻¹` equals
`H`. Hence conjugation `σ_*` is (up to the `eqToHom` transport of this equality)
an endomorphism of `Hⁿ(H, A|_H)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — σHσ⁻¹ = H for normal H
theorem conjSubgroup_eq_self (σ : G) : conjSubgroup H σ = H := by
  ext x
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ‹H.Normal›.conj_mem h hh σ
  · intro hx
    refine ⟨σ⁻¹ * x * σ, by simpa using ‹H.Normal›.conj_mem x hx σ⁻¹, ?_⟩
    change σ * (σ⁻¹ * x * σ) * σ⁻¹ = x
    group

/-- **Degree-0 triviality** (blueprint `foundations:conj`, tex line 816): for a
normal `H ⊴ G` and `τ ∈ H`, conjugation `τ_*` is the identity on `H⁰(H, A|_H)`.
Direct: on `(A|_H)^H` the conjugation coefficient acts by `a ↦ τ · a = a`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — degree 0
theorem conj_zero_eq_id_of_mem (τ : G) (hτ : τ ∈ H) :
    conj A H τ 0 = eqToHom (by rw [conjSubgroup_eq_self H τ]) := by
  -- `A|_H` over `H` and `A|_{τHτ⁻¹}` over `τHτ⁻¹` both have underlying module `A`;
  -- degree-0 cohomology injects into `A` via the monomorphism
  -- `H0Iso.hom ≫ shortComplexH0.f` (the invariants inclusion).
  -- `eqToHom` composed with the invariants inclusion over `τHτ⁻¹` equals the
  -- invariants inclusion over `H`; proved by substituting `τHτ⁻¹ = H`.
  have key : ∀ (K : Subgroup G) (_ : K = H)
      (p : groupCohomology (Rep.res H.subtype A) 0 = groupCohomology (Rep.res K.subtype A) 0),
      eqToHom p ≫ (groupCohomology.H0Iso (Rep.res K.subtype A)).hom ≫
            (groupCohomology.shortComplexH0 (Rep.res K.subtype A)).f =
        (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫
          (groupCohomology.shortComplexH0 (Rep.res H.subtype A)).f := by
    rintro K rfl p
    simp
  -- Cancel the monomorphism `H0Iso.hom ≫ shortComplexH0.f` over `τHτ⁻¹`.
  have hmf : Mono (groupCohomology.shortComplexH0 (Rep.res (conjSubgroup H τ).subtype A)).f :=
    inferInstance
  have : Mono ((groupCohomology.H0Iso (Rep.res (conjSubgroup H τ).subtype A)).hom ≫
      (groupCohomology.shortComplexH0 (Rep.res (conjSubgroup H τ).subtype A)).f) :=
    mono_comp' inferInstance hmf
  rw [← cancel_mono ((groupCohomology.H0Iso (Rep.res (conjSubgroup H τ).subtype A)).hom ≫
    (groupCohomology.shortComplexH0 (Rep.res (conjSubgroup H τ).subtype A)).f)]
  rw [key (conjSubgroup H τ) (conjSubgroup_eq_self H τ)]
  -- `conj = groupCohomology.map`; use Mathlib's `map_H0Iso_hom_f` naturality.
  change groupCohomology.map (conjHom H τ) (conjCoeff A H τ) 0 ≫ _ = _
  rw [groupCohomology.map_H0Iso_hom_f]
  -- Cancel the isomorphism `H0Iso.hom` over `H`; reduces to: the conjugation
  -- coefficient `a ↦ τ · a` is the identity on `(A|_H)^H` (since `τ ∈ H`).
  refine (cancel_epi (groupCohomology.H0Iso (Rep.res H.subtype A)).hom).mpr ?_
  apply ModuleCat.hom_ext
  ext a
  exact a.2 ⟨τ, hτ⟩

/-- **Triviality of the `H`-action** (blueprint `foundations:conj`, Prop. 1.18,
tex line 795): for a normal `H ⊴ G` and `τ ∈ H`, conjugation `τ_*` is the
identity on `Hⁿ(H, A|_H)` for every `n` (transported along `σHσ⁻¹ = H`). This is
the statement that `H` acts trivially on `Hⁿ(H, A)`, making it a `G/H`-module.

Degree `0` is `conj_zero_eq_id_of_mem`; the higher degrees `n > 0` follow by
dimension shifting (`shiftUpIter_δ` surjective/iso, `foundations:dim-shift`)
through the commuting square `conj_shiftUpIter_δ_naturality`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — H acts trivially on Hⁿ(H,A)
theorem conj_eq_id_of_mem (τ : G) (hτ : τ ∈ H) (n : ℕ) :
    conj A H τ n = eqToHom (by rw [conjSubgroup_eq_self H τ]) := by
  -- The iterated shift `δ^n : H⁰(H, A_n) → Hⁿ(H, A)` is surjective, so it
  -- suffices to check the identity after precomposing with it.
  have : Epi (shiftUpIter_δ A H 0 n) := shiftUpIter_δ_surjective A H n
  -- Naturality of `δ^n` under conjugation, at source degree `0`, `p = n`:
  --   `δ^n ≫ σ_*(A) = σ_*(A_n) ≫ δ^n`.
  have nat := conj_shiftUpIter_δ_naturality A H τ 0 n
  -- On `H⁰(H, A_n)` conjugation is already the identity (degree-0 triviality,
  -- `foundations-7-1-2-1`), applied to the shifted module `A_n = shiftUpIter A n`.
  rw [conj_zero_eq_id_of_mem (A := shiftUpIter A n) (H := H) τ hτ] at nat
  -- Transport of the `eqToHom` (from `conjSubgroup … = H`) past `δ^n`: proved by
  -- substituting `conjSubgroup H τ = H`, after which every `eqToHom` is `𝟙`.
  have key : ∀ (K : Subgroup G) (_ : K = H)
      (e0 : groupCohomology (Rep.res H.subtype (shiftUpIter A n)) 0 =
          groupCohomology (Rep.res K.subtype (shiftUpIter A n)) 0)
      (e' : groupCohomology (Rep.res H.subtype A) (0 + n) =
          groupCohomology (Rep.res K.subtype A) (0 + n)),
      eqToHom e0 ≫ shiftUpIter_δ A K 0 n
        = shiftUpIter_δ A H 0 n ≫ eqToHom e' := by
    rintro K rfl e0 e'
    simp
  -- Move the goal from degree `n` to `0 + n` so the epi's codomain matches.
  rw [show n = 0 + n from (Nat.zero_add n).symm]
  -- Cancel the epi `δ^n` on the left.
  rw [← cancel_epi (shiftUpIter_δ A H 0 n), nat]
  exact key (conjSubgroup H τ) (conjSubgroup_eq_self H τ) _ _

/-- **`σ_* = id` on `Hⁿ(G, A)`** (blueprint `foundations:conj`, Prop. 1.18, the
"in particular" clause, case `H = G`): for every `σ ∈ G` and every `n`,
conjugation by `σ` is the identity on `Hⁿ(⊤, A|_⊤) ≅ Hⁿ(G, A)`. Immediate from
`conj_eq_id_of_mem` at `H = ⊤` (every `σ ∈ ⊤`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — σ_* = id on Hⁿ(G,A)
theorem conj_top_eq_id (A : Rep k G) (σ : G) (n : ℕ) :
    conj A ⊤ σ n = eqToHom (by rw [conjSubgroup_eq_self ⊤ σ]) :=
  conj_eq_id_of_mem A ⊤ σ (Subgroup.mem_top σ) n

/-! ### The `G/H`-module structure on `Hⁿ(H, A)` (`foundations:conj`, final clause)

Blueprint `foundations:conj` (Prop. 1.18) concludes: since the normal subgroup
`H ⊴ G` acts *trivially* on `Hⁿ(H, A)` (`conj_eq_id_of_mem`), the `G`-action
`σ ↦ σ_*` (conjugation, `conj`) on `Hⁿ(H, A|_H)` descends to a `G/H`-module
structure. We package this as a genuine `Representation k (G ⧸ H)` on the
cohomology module, obtained by factoring the `G`-action through `G/H`. -/

/-- Transport of the conjugation map along an equality of subgroups: for `K = K'`
the square relating `conj A K` and `conj A K'` (via the corresponding `eqToHom`
transports on source and target) commutes. Proved by substituting `K = K'`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of `conj` in the subgroup
theorem conj_eqToHom_transport (B : Rep k G) {K K' : Subgroup G} (h : K = K')
    (σ : G) (n : ℕ) :
    eqToHom (show groupCohomology (Rep.res K.subtype B) n
          = groupCohomology (Rep.res K'.subtype B) n by rw [h]) ≫ conj B K' σ n
      = conj B K σ n ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- The conjugation *endomorphism* `σ_* : Hⁿ(H, A|_H) → Hⁿ(H, A|_H)` for a normal
`H ⊴ G`: the conjugation map `conj A H σ n` post-composed with the transport
`eqToHom` of `conjSubgroup H σ = H`. This is the underlying `G`-action whose
descent to `G/H` is `conjQuotientRepresentation`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — σ_* as an endomorphism of Hⁿ(H,A)
noncomputable def conjEndo (σ : G) (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology (Rep.res H.subtype A) n :=
  conj A H σ n ≫ eqToHom (by rw [conjSubgroup_eq_self H σ])

/-- Identity law for the conjugation endomorphism: `1_* = id`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conjEndo_one (n : ℕ) : conjEndo A H 1 n = 𝟙 _ := by
  rw [conjEndo, conj_one, eqToHom_trans, eqToHom_refl]

/-- Composition law for the conjugation endomorphism: `(στ)_* = σ_* ∘ τ_*` (in
categorical order `τ_* ≫ σ_*`). Combines `conj_mul` with the subgroup transport
`conj_eqToHom_transport` and the normality identity `conjSubgroup_eq_self`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — (στ)_* = σ_* ∘ τ_*
theorem conjEndo_mul (σ τ : G) (n : ℕ) :
    conjEndo A H (σ * τ) n = conjEndo A H τ n ≫ conjEndo A H σ n := by
  simp only [conjEndo, Category.assoc]
  rw [← Category.assoc (eqToHom _) (conj A H σ n),
    conj_eqToHom_transport A (conjSubgroup_eq_self H τ) σ n]
  simp only [Category.assoc]
  rw [← Category.assoc (conj A H τ n) (conj A (conjSubgroup H τ) σ n), conj_mul]
  simp

/-- The conjugation endomorphism is the identity for `τ ∈ H` (triviality of the
`H`-action, `conj_eq_id_of_mem`). This is what lets the `G`-action factor through
`G/H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — τ_* = id for τ ∈ H
theorem conjEndo_eq_id_of_mem (τ : G) (hτ : τ ∈ H) (n : ℕ) :
    conjEndo A H τ n = 𝟙 _ := by
  rw [conjEndo, conj_eq_id_of_mem A H τ hτ n, eqToHom_trans, eqToHom_refl]

/-- **Coset invariance of the conjugation endomorphism** (blueprint
`foundations:conj`, Prop. 1.18): since `H` acts trivially on `Hⁿ(H, A)`, the
endomorphism `σ_*` depends only on the left coset `σH`. If `σH = τH` then
`σ_* = τ_*`. This is what makes `quotNorm` (a sum over `G/H` of the `σ_*`)
well-defined and is the key to `res∘cor = N_{G/H}`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — σ_* depends only on the coset σH
theorem conjEndo_coset_eq (σ τ : G) (h : (σ : G ⧸ H) = τ) (n : ℕ) :
    conjEndo A H σ n = conjEndo A H τ n := by
  have hmem : σ⁻¹ * τ ∈ H := QuotientGroup.eq.mp h
  have hτ : τ = σ * (σ⁻¹ * τ) := by group
  rw [hτ, conjEndo_mul, conjEndo_eq_id_of_mem A H _ hmem n, Category.id_comp]

/-- The `G`-action `σ ↦ σ_*` on `Hⁿ(H, A|_H)` as a monoid homomorphism into the
linear endomorphisms of the cohomology module, i.e. a `Representation k G`. The
multiplicativity is `conjEndo_mul` (composition of endomorphisms is `Module.End`
multiplication). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — the G-action on Hⁿ(H,A)
noncomputable def conjRepresentation (n : ℕ) :
    Representation k G (groupCohomology (Rep.res H.subtype A) n) where
  toFun σ := (conjEndo A H σ n).hom
  map_one' := by rw [conjEndo_one]; rfl
  map_mul' σ τ := by
    change (conjEndo A H (σ * τ) n).hom = (conjEndo A H σ n).hom * (conjEndo A H τ n).hom
    rw [conjEndo_mul]; rfl

/-- **The `G/H`-module structure on `Hⁿ(H, A)`** (blueprint `foundations:conj`,
Prop. 1.18, final clause): since the normal subgroup `H ⊴ G` acts trivially on
`Hⁿ(H, A|_H)` (`conjEndo_eq_id_of_mem`), the `G`-action `conjRepresentation`
descends to a `Representation k (G ⧸ H)` on the cohomology module, obtained by
factoring through the quotient (`QuotientGroup.lift`). -/
-- blueprint.tex foundations:conj (Prop. 1.18) — Hⁿ(H,A) is a G/H-module
noncomputable def conjQuotientRepresentation (n : ℕ) :
    Representation k (G ⧸ H) (groupCohomology (Rep.res H.subtype A) n) :=
  QuotientGroup.lift H (conjRepresentation A H n) (fun τ hτ => by
    change (conjEndo A H τ n).hom = 1
    rw [conjEndo_eq_id_of_mem A H τ hτ n]; rfl)

/-- The `G/H`-action of a class `⟦σ⟧` on `Hⁿ(H, A)` is the conjugation
endomorphism `σ_*`; the defining compatibility of `conjQuotientRepresentation`
with the underlying `G`-action `conjRepresentation`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
@[simp]
theorem conjQuotientRepresentation_mk (σ : G) (n : ℕ) :
    conjQuotientRepresentation A H n (σ : G ⧸ H) = (conjEndo A H σ n).hom :=
  rfl

end ConjTriviality

/-! ## `res^G_H ∘ cor^H_G = N_{G/H}` for a normal subgroup (`foundations:cor-res`)

Second identity of blueprint `foundations:cor-res` (Cor. 1.21): for a *normal*
open subgroup `H ◁ G`, restriction after corestriction is the norm `N_{G/H}`
(`quotNorm`).  Assembled from the double-coset formula specialized to `U = V = H`
(`res_cor_eq_sum_dcTerm` + `dcTerm_self_normal`), by reindexing the double-coset
sum `H\G/H` along the bijection `dcQuotEquiv : H\G/H ≃ G/H` (valid because `H`
is normal — every double coset `HσH` is the single left coset `σH`) and using
that `σ_*` depends only on the coset `σH` (`conjEndo_coset_eq`, the triviality of
the `H`-action from `foundations:conj`). -/

section ResCorNorm

variable (H : Subgroup G) [H.Normal]

/-- **Double coset ↔ left coset for a normal subgroup.** For `H ◁ G` every double
coset `HσH` collapses to the single left coset `σH` (`Hσ = σH`), giving a
bijection `H\G/H ≃ G/H`, `HσH ↦ σH`. Used to reindex the double-coset sum in
`res_comp_cor`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — H\G/H ≃ G/H for H normal
noncomputable def dcQuotEquiv :
    DoubleCoset.Quotient (H : Set G) H ≃ G ⧸ H where
  toFun q := Quotient.liftOn' q (fun g => (g : G ⧸ H)) (by
    intro a b hab
    obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hab
    rw [QuotientGroup.eq]
    rw [show a⁻¹ * (h * a * k) = (a⁻¹ * h * a) * k by group]
    exact H.mul_mem (by simpa using ‹H.Normal›.conj_mem h hh a⁻¹) hk)
  invFun x := Quotient.liftOn' x (fun g => DoubleCoset.mk H H g) (by
    intro a b hab
    have hm : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    rw [DoubleCoset.eq]
    exact ⟨1, H.one_mem, a⁻¹ * b, hm, by group⟩)
  left_inv := by
    rintro q; refine Quotient.inductionOn' q fun g => ?_; rfl
  right_inv := by
    rintro x; refine Quotient.inductionOn' x fun g => ?_; rfl

variable (A : Rep k G) [Fintype (G ⧸ H)]

/-- **`res^G_H ∘ cor^H_G = N_{G/H}`** (blueprint `foundations:cor-res`, second
identity). For a *normal* open subgroup `H ◁ G`, restriction after corestriction
is the norm `N_{G/H}` over `G/H` acting through the conjugation maps `σ_*`
(`quotNorm`). This is the double-coset formula (`foundations:double-coset`)
specialized to `V = U = H` normal: each double-coset summand collapses to `σ_*`
(`dcTerm_self_normal`), and reindexing `H\G/H ≃ G/H` (`dcQuotEquiv`) with the
coset invariance of `σ_*` (`conjEndo_coset_eq`) recovers `quotNorm`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — res∘cor = N_{G/H} (H normal)
theorem res_comp_cor (n : ℕ) :
    cor A H n ≫ res A H n = quotNorm A H n := by
  rw [res_cor_eq_sum_dcTerm H H A n,
    Finset.sum_congr rfl (fun q _ => dcTerm_self_normal A H (dcRep H H q) n), quotNorm]
  refine Fintype.sum_equiv (dcQuotEquiv H) _ _
    (fun q : DoubleCoset.Quotient (H : Set G) H => ?_)
  have hcos : (QuotientGroup.mk (dcRep H H q) : G ⧸ H)
      = QuotientGroup.mk (Quotient.out (dcQuotEquiv H q)) := by
    rw [show (QuotientGroup.mk (Quotient.out (dcQuotEquiv H q)) : G ⧸ H)
          = dcQuotEquiv H q from Quotient.out_eq' _]
    show (QuotientGroup.mk (dcRep H H q) : G ⧸ H) = dcQuotEquiv H q
    conv_rhs => rw [← DoubleCoset.out_eq' H H q]
    rfl
  change conjEndo A H (dcRep H H q) n = conjEndo A H (Quotient.out (dcQuotEquiv H q)) n
  exact conjEndo_coset_eq A H _ _ hcos n

end ResCorNorm

end CFT.Foundations
