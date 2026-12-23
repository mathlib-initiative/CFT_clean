/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
/-
Compatibility of the snake connecting map with `restrictionHomologyIso`.
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The snake `δ` commutes with `restrictionHomologyIso`

This is the general homological-algebra lemma needed by
`TateCohomology.tateδ_comp_isoGroupCohomology` (Step 1, see the module docstring
of `CFT/Foundations/TateGroupCohomologyDelta.lean`).

Let `e : c.Embedding c'` be an embedding of complex shapes (with `[e.IsRelIff]`)
and `S` a short exact sequence of `c'`-indexed homological complexes in an abelian
category `C`.  Restricting along `e` gives a short exact sequence
`S.map (e.restrictionFunctor C)` of `c`-indexed complexes.  For two consecutive
degrees `n₀`, `n₁` of `c` (with images `n₀'`, `n₁'` in `c'`), the snake connecting
map `HomologicalComplex.HomologySequence.δ` of the *restricted* sequence, once
transported through `HomologicalComplex.restrictionHomologyIso`, coincides with the
snake connecting map of the *original* sequence:

```
δ(restricted)  ≫  (restrictionHomologyIso at n₁)
  = (restrictionHomologyIso at n₀)  ≫  δ(original).
```

The proof assembles a morphism of `ShortComplex.SnakeInput`s from the snake diagram
of the restricted sequence to that of the original one, whose four vertical
components are built out of `restrictionHomologyIso`, `restrictionCyclesIso` and
`restrictionOpcyclesIso`, and then invokes `ShortComplex.SnakeInput.naturality_δ`.

This matches the shapes used by `CochainComplex.ConnectData.homologyIsoPos`
(`restrictionHomologyIso (embeddingUpIntGE 0) (n-1) n (n+1) …`); the concrete
instantiation for the Tate complex is done by `tate-nakayama-4-1-2-2-1-1-2`.

The statement is a general homological-algebra fact and is deliberately phrased for
an arbitrary short exact sequence of `c'`-complexes, not just the Tate complex.
-/

@[expose] public section

open CategoryTheory Category Limits HomologicalComplex

namespace TateCohomology

universe u v

section Naturality

variable {C ι ι' : Type*} [Category C] [Abelian C]
  {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]
  {K L : HomologicalComplex C c'} (φ : K ⟶ L)

/-! ### Naturality of the restriction homology isomorphisms in the complex -/

variable (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
  {i' j' k' : ι'} (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f k = k')
  (hi'' : c'.prev j' = i') (hk'' : c'.next j' = k')

/-- Naturality of `restrictionCyclesIso` in the complex. -/
@[reassoc]
lemma restrictionCyclesIso_hom_cyclesMap :
    (K.restrictionCyclesIso e j k hk hj' hk' hk'').hom ≫ cyclesMap φ j' =
      cyclesMap (restrictionMap φ e) j ≫ (L.restrictionCyclesIso e j k hk hj' hk' hk'').hom := by
  rw [← cancel_mono (L.iCycles j'), assoc, assoc, cyclesMap_i,
    restrictionCyclesIso_hom_iCycles, restrictionCyclesIso_hom_iCycles_assoc,
    cyclesMap_i_assoc, restrictionMap_f' φ e hj']
  simp

/-- Naturality of `restrictionOpcyclesIso` in the complex. -/
lemma restrictionOpcyclesIso_hom_opcyclesMap :
    (K.restrictionOpcyclesIso e i j hi hi' hj' hi'').hom ≫ opcyclesMap φ j' =
      opcyclesMap (restrictionMap φ e) j ≫
        (L.restrictionOpcyclesIso e i j hi hi' hj' hi'').hom := by
  rw [← cancel_epi ((K.restriction e).pOpcycles j), pOpcycles_restrictionOpcyclesIso_hom_assoc,
    p_opcyclesMap, p_opcyclesMap_assoc, pOpcycles_restrictionOpcyclesIso_hom,
    restrictionMap_f' φ e hj']
  simp

/-- Naturality of `restrictionOpcyclesIso` in the complex, inverse form. -/
@[reassoc]
lemma restrictionOpcyclesIso_inv_opcyclesMap :
    opcyclesMap φ j' ≫ (L.restrictionOpcyclesIso e i j hi hi' hj' hi'').inv =
      (K.restrictionOpcyclesIso e i j hi hi' hj' hi'').inv ≫
        opcyclesMap (restrictionMap φ e) j := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, restrictionOpcyclesIso_hom_opcyclesMap]

/-- Naturality of `restrictionHomologyIso` in the complex. -/
lemma restrictionHomologyIso_hom_homologyMap :
    (K.restrictionHomologyIso e i j k hi hk hi' hj' hk' hi'' hk'').hom ≫ homologyMap φ j' =
      homologyMap (restrictionMap φ e) j ≫
        (L.restrictionHomologyIso e i j k hi hk hi' hj' hk' hi'' hk'').hom := by
  rw [← cancel_epi ((K.restriction e).homologyπ j), homologyπ_restrictionHomologyIso_hom_assoc,
    homologyπ_naturality, homologyπ_naturality_assoc, homologyπ_restrictionHomologyIso_hom,
    restrictionCyclesIso_hom_cyclesMap_assoc]

/-- Naturality of `restrictionHomologyIso` in the complex, inverse form. -/
@[reassoc]
lemma restrictionHomologyIso_inv_homologyMap :
    homologyMap φ j' ≫ (L.restrictionHomologyIso e i j k hi hk hi' hj' hk' hi'' hk'').inv =
      (K.restrictionHomologyIso e i j k hi hk hi' hj' hk' hi'' hk'').inv ≫
        homologyMap (restrictionMap φ e) j := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, restrictionHomologyIso_hom_homologyMap]

end Naturality

section Snake

variable {C ι ι' : Type*} [Category C] [Abelian C]
  {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]
  (K : HomologicalComplex C c')

variable (n₀ n₁ : ι) (hn : c.Rel n₀ n₁) (p₀ s₁ : ι)
  (hp₀ : c.prev n₀ = p₀) (hs₁ : c.next n₁ = s₁)
  {n₀' n₁' p₀' s₁' : ι'} (h₀ : e.f n₀ = n₀') (h₁ : e.f n₁ = n₁')
  (hp₀' : e.f p₀ = p₀') (hs₁' : e.f s₁ = s₁')
  (hn' : c'.Rel n₀' n₁')
  (hp₀'' : c'.prev n₀' = p₀') (hs₁'' : c'.next n₁' = s₁')

/-- Compatibility of `opcyclesToCycles` with the restriction isomorphisms. -/
lemma restrictionOpcyclesIso_hom_opcyclesToCycles :
    (K.restrictionOpcyclesIso e p₀ n₀ hp₀ hp₀' h₀ hp₀'').hom ≫ K.opcyclesToCycles n₀' n₁' =
      (K.restriction e).opcyclesToCycles n₀ n₁ ≫
        (K.restrictionCyclesIso e n₁ s₁ hs₁ h₁ hs₁' hs₁'').hom := by
  rw [← cancel_epi ((K.restriction e).pOpcycles n₀), ← cancel_mono (K.iCycles n₁'),
    assoc, assoc, assoc, assoc, restrictionCyclesIso_hom_iCycles,
    pOpcycles_restrictionOpcyclesIso_hom_assoc, pOpcycles_opcyclesToCycles_iCycles,
    pOpcycles_opcyclesToCycles_iCycles_assoc, K.restriction_d_eq (e := e) h₀ h₁]
  simp

/-- **The snake `δ` commutes with `restrictionHomologyIso`.**

For a short exact sequence `S` of `c'`-indexed complexes and two consecutive
degrees `n₀`, `n₁` of `c` (with images `n₀'`, `n₁'`), the snake connecting map of
the restricted sequence `S.map (e.restrictionFunctor C)`, transported through
`restrictionHomologyIso`, agrees with the snake connecting map of `S`.

This is the general homological-algebra input to
`TateCohomology.tateδ_comp_isoGroupCohomology` (Step 1). -/
theorem restrictionShortExact_δ_restrictionHomologyIso
    {S : ShortComplex (HomologicalComplex C c')} (hS : S.ShortExact) :
    (show (S.map (e.restrictionFunctor C)).ShortExact from
        HomologicalComplex.shortExact_of_degreewise_shortExact _
          (fun i => by
            have := hS.mono_f; have := hS.epi_g
            exact hS.map (HomologicalComplex.eval C c' (e.f i)))).δ n₀ n₁ hn ≫
      (S.X₁.restrictionHomologyIso e n₀ n₁ s₁ (c.prev_eq' hn) hs₁ h₀ h₁ hs₁'
        (c'.prev_eq' hn') hs₁'').hom =
    (S.X₃.restrictionHomologyIso e p₀ n₀ n₁ hp₀ (c.next_eq' hn) hp₀' h₀ h₁ hp₀''
        (c'.next_eq' hn')).hom ≫ hS.δ n₀' n₁' hn' := by
  have hmono := hS.mono_f
  have hepi := hS.epi_g
  set hS' : (S.map (e.restrictionFunctor C)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun i => hS.map (HomologicalComplex.eval C c' (e.f i))) with hS'_def
  -- Assemble the morphism of snake inputs from the restricted diagram to the original one.
  let f : HomologicalComplex.HomologySequence.snakeInput hS' n₀ n₁ hn ⟶
      HomologicalComplex.HomologySequence.snakeInput hS n₀' n₁' hn' :=
    { f₀ :=
        { τ₁ := (S.X₁.restrictionHomologyIso e p₀ n₀ n₁ hp₀ (c.next_eq' hn) hp₀' h₀ h₁ hp₀''
            (c'.next_eq' hn')).hom
          τ₂ := (S.X₂.restrictionHomologyIso e p₀ n₀ n₁ hp₀ (c.next_eq' hn) hp₀' h₀ h₁ hp₀''
            (c'.next_eq' hn')).hom
          τ₃ := (S.X₃.restrictionHomologyIso e p₀ n₀ n₁ hp₀ (c.next_eq' hn) hp₀' h₀ h₁ hp₀''
            (c'.next_eq' hn')).hom
          comm₁₂ := (restrictionHomologyIso_hom_homologyMap e S.f p₀ n₀ n₁ hp₀ (c.next_eq' hn)
            hp₀' h₀ h₁ hp₀'' (c'.next_eq' hn'))
          comm₂₃ := (restrictionHomologyIso_hom_homologyMap e S.g p₀ n₀ n₁ hp₀ (c.next_eq' hn)
            hp₀' h₀ h₁ hp₀'' (c'.next_eq' hn')) }
      f₁ :=
        { τ₁ := (S.X₁.restrictionOpcyclesIso e p₀ n₀ hp₀ hp₀' h₀ hp₀'').hom
          τ₂ := (S.X₂.restrictionOpcyclesIso e p₀ n₀ hp₀ hp₀' h₀ hp₀'').hom
          τ₃ := (S.X₃.restrictionOpcyclesIso e p₀ n₀ hp₀ hp₀' h₀ hp₀'').hom
          comm₁₂ := (restrictionOpcyclesIso_hom_opcyclesMap e S.f p₀ n₀ hp₀ hp₀' h₀ hp₀'')
          comm₂₃ := (restrictionOpcyclesIso_hom_opcyclesMap e S.g p₀ n₀ hp₀ hp₀' h₀ hp₀'') }
      f₂ :=
        { τ₁ := (S.X₁.restrictionCyclesIso e n₁ s₁ hs₁ h₁ hs₁' hs₁'').hom
          τ₂ := (S.X₂.restrictionCyclesIso e n₁ s₁ hs₁ h₁ hs₁' hs₁'').hom
          τ₃ := (S.X₃.restrictionCyclesIso e n₁ s₁ hs₁ h₁ hs₁' hs₁'').hom
          comm₁₂ := (restrictionCyclesIso_hom_cyclesMap e S.f n₁ s₁ hs₁ h₁ hs₁' hs₁'')
          comm₂₃ := (restrictionCyclesIso_hom_cyclesMap e S.g n₁ s₁ hs₁ h₁ hs₁' hs₁'') }
      f₃ :=
        { τ₁ := (S.X₁.restrictionHomologyIso e n₀ n₁ s₁ (c.prev_eq' hn) hs₁ h₀ h₁ hs₁'
            (c'.prev_eq' hn') hs₁'').hom
          τ₂ := (S.X₂.restrictionHomologyIso e n₀ n₁ s₁ (c.prev_eq' hn) hs₁ h₀ h₁ hs₁'
            (c'.prev_eq' hn') hs₁'').hom
          τ₃ := (S.X₃.restrictionHomologyIso e n₀ n₁ s₁ (c.prev_eq' hn) hs₁ h₀ h₁ hs₁'
            (c'.prev_eq' hn') hs₁'').hom
          comm₁₂ := (restrictionHomologyIso_hom_homologyMap e S.f n₀ n₁ s₁ (c.prev_eq' hn) hs₁
            h₀ h₁ hs₁' (c'.prev_eq' hn') hs₁'')
          comm₂₃ := (restrictionHomologyIso_hom_homologyMap e S.g n₀ n₁ s₁ (c.prev_eq' hn) hs₁
            h₀ h₁ hs₁' (c'.prev_eq' hn') hs₁'') }
      comm₀₁ := by
        ext <;> exact
          (HomologicalComplex.restrictionHomologyIso_hom_homologyι _ e _ _ _ _ _ _ _ _ _ _)
      comm₁₂ := by
        ext <;> exact
          (restrictionOpcyclesIso_hom_opcyclesToCycles e _ n₀ n₁ p₀ s₁ hp₀ hs₁ h₀ h₁ hp₀' hs₁'
            hp₀'' hs₁'')
      comm₂₃ := by
        ext <;> exact
          (HomologicalComplex.homologyπ_restrictionHomologyIso_hom _ e _ _ _ _ _ _ _ _ _ _).symm }
  exact ShortComplex.SnakeInput.naturality_δ f

end Snake

end TateCohomology
