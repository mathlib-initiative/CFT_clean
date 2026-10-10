/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixed

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake


/-!
# Part 9(b): the snake-input morphism `U ⟶ M` and the raw δ-naturality square

This module is part (b) of the snake-vs-snake `δ` core for the zero-branch bridge
(`profinite-cup-8-6-1-1-2-4-1-2`, blueprint `\label{cf:tate-les-lc}`(i)).  It
builds the `ShortComplex.SnakeInput.Hom`

    unMixedSnakeHomU : normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj
                          ⟶ unMixedSnakeInput A' A A'' i j hij hexact hmono U hsurj

whose:

* top leg `f₁` is the coinvariants projection `π` (the natural transformation
  `Rep.coinvariantsMk k (G⧸U)` applied objectwise to `unSurjColumn A A'' j U`),
  taking the bare `forget₂`-layer row `L₁` of the `U`-snake to the coinvariants
  row `L₁` of the mixed input `M`;
* bottom leg `f₂` is the identity on the shared full-`G` invariants row `(·)^G`
  (both `U` and `M` have bottom row `(ShortComplex.mk i j hij).map
  (Rep.invariantsFunctor k G)`);
* `f₀` / `f₃` are the `kernel.map` / `cokernel.map` induced by the middle square
  `π ; unMixedVert = normVertUN`.

The commuting middle square `comm₁₂` reduces, via the factorization
`unLayerNorm / unResidualNorm = π ; N_{G⧸U} ; incl` established in
`profinite-cup-8-6-1-1-2-4-1-1` (`unLayerNorm_factor`, `unResidualNorm_factor`),
to the objectwise norm-factorization identities.

Applying `ShortComplex.SnakeInput.naturality_δ` to this morphism yields the raw
δ-naturality square

    unSnakeδRaw ≫ f₃.τ₁ = f₀.τ₃ ≫ (unMixedSnakeInput …).δ

(`unMixedSnakeδ_naturalityU`), the `U`-side companion of the `N ⟶ M` square built
by the sibling child `…-4-1-3`.  Conjugating this raw square through the `U`-side
presentation isos `unSnakeL₀X₃Iso` / `unSnakeL₃X₁Iso` yields the transported
identity `unMixedSnakeδ_transportU` (child `…-4-1-2-1`), which places the honest
terminal connecting map `unSnakeδ_U` on the left and the mixed-input `δ` on the
right, intertwined by the objectwise legs `f₀.τ₃` (the `kernelBridgeNegOne` source
bracket) and `f₃.τ₁` (cokernel-side conjugation).

## Reuse

We reuse `normSnakeInputUN`, `normVertUN`, `unSnakeδRaw`
(`TateLESBoundaryZeroSnakeLayer.lean`), `unMixedSnakeInput`, `unMixedVert`,
`unInvariantsInclVert`, `unLayerNorm_factor`, `unResidualNorm_factor`
(`TateLESBoundaryZeroSnakeMixed.lean`), `normVert`
(`ProfiniteCohomology/NormSnake.lean`), `Rep.coinvariantsMk`, `ShortComplex.mapNatTrans`,
and `ShortComplex.SnakeInput.naturality_δ` (Mathlib), mirroring the whole-layer
template `ContinuousCohomology.normSnakeHom` (`NormSnakeDeflation.lean:151`).
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The coinvariants projection `π : U.L₁ ⟶ M.L₁` -/

/-- **The top leg `f₁ = π`: the coinvariants projection.**  The natural
transformation `Rep.coinvariantsMk k (G⧸U)` (`forget₂ ⟶ coinvariantsFunctor`)
applied objectwise to `unSurjColumn A A'' j U`, i.e. the morphism of short
complexes over `ModuleCat.{u} k` from the bare `forget₂`-layer row (the top row
of `normSnakeInputUN`) to the coinvariants row (the top row of
`unMixedSnakeInput`). -/
-- blueprint.tex cf:tate-les-lc(i) (top leg = coinvariants projection π, bare→coinv)
noncomputable def unMixedCoinvProj (A A'' : Rep k G) (j : A ⟶ A'')
    (U : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j U).map (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k))
      ⟶ (unSurjColumn A A'' j U).map (Rep.coinvariantsFunctor k (G ⧸ U.toSubgroup)) :=
  (unSurjColumn A A'' j U).mapNatTrans (Rep.coinvariantsMk k (G ⧸ U.toSubgroup))

@[simp] lemma unMixedCoinvProj_τ₁ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unMixedCoinvProj A A'' j U).τ₁
      = (Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unSurjColumn A A'' j U).X₁ := rfl

@[simp] lemma unMixedCoinvProj_τ₂ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unMixedCoinvProj A A'' j U).τ₂
      = (Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unSurjColumn A A'' j U).X₂ := rfl

@[simp] lemma unMixedCoinvProj_τ₃ (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    (unMixedCoinvProj A A'' j U).τ₃
      = (Rep.coinvariantsMk k (G ⧸ U.toSubgroup)).app (unSurjColumn A A'' j U).X₃ := rfl

/-- **The middle square `π ; unMixedVert = normVertUN` (objectwise).**  For the
level-`U` `\UN`-surjectivity SES, precomposing the mixed vertical
`unMixedVert = normVert(G⧸U) ; incl` with the coinvariants projection `π` recovers
the bare norm vertical `normVertUN = N_{G/U}`.  Each of the three components is
the objectwise norm factorization `N_{G/U} = π ; N_{G⧸U} ; incl`
(`unResidualNorm_factor` on `X₁`, `unLayerNorm_factor` on `X₂`/`X₃`). -/
-- blueprint.tex cf:tate-les-lc(i) (middle square π ; unMixedVert = normVertUN)
theorem unMixedCoinvProj_comp_unMixedVert (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] :
    unMixedCoinvProj A A'' j U ≫ unMixedVert A' A A'' i j hij hexact hmono U
      = normVertUN A' A A'' i j hij hexact hmono U := by
  -- Componentwise (via `ShortComplex.hom_ext`) this is the objectwise norm
  -- factorization `N_{G/U} = π ; N_{G⧸U} ; incl` (`unResidualNorm_factor` on `X₁`,
  -- `unLayerNorm_factor` on `X₂`/`X₃`): on each component `unMixedCoinvProj.τᵢ` is
  -- `coinvariantsMk.app` (`mapNatTrans_τᵢ`), and `unMixedVert = normVert ≫ incl`
  -- (`normVert_τᵢ`, `unInvariantsInclVert_τᵢ`).
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
  · rw [normVertUN_τ₁, unResidualNorm_factor A' A A'' i j hij hexact hmono U,
      ShortComplex.comp_τ₁, unMixedCoinvProj_τ₁, unMixedVert, ShortComplex.comp_τ₁, normVert_τ₁,
      unInvariantsInclVert_τ₁, ModuleCat.ofHom_comp, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom,
      ← Rep.coinvariantsMk_app_hom, ModuleCat.ofHom_hom, Category.assoc]
    rfl
  · rw [normVertUN_τ₂, unLayerNorm_factor A U,
      ShortComplex.comp_τ₂, unMixedCoinvProj_τ₂, unMixedVert, ShortComplex.comp_τ₂, normVert_τ₂,
      unInvariantsInclVert_τ₂, ModuleCat.ofHom_comp, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom,
      ← Rep.coinvariantsMk_app_hom, ModuleCat.ofHom_hom, Category.assoc]
    rfl
  · rw [normVertUN_τ₃, unLayerNorm_factor A'' U,
      ShortComplex.comp_τ₃, unMixedCoinvProj_τ₃, unMixedVert, ShortComplex.comp_τ₃, normVert_τ₃,
      unInvariantsInclVert_τ₃, ModuleCat.ofHom_comp, ModuleCat.ofHom_comp, ModuleCat.ofHom_hom,
      ← Rep.coinvariantsMk_app_hom, ModuleCat.ofHom_hom, Category.assoc]
    rfl

/-! ## The snake-input morphism `U ⟶ M` -/

/-- **The snake-input morphism `U ⟶ M`.**  The `ShortComplex.SnakeInput.Hom`
from `normSnakeInputUN` (the bare `U`-snake) to `unMixedSnakeInput` (the mixed
input `M`), with top leg the coinvariants projection `π` (`unMixedCoinvProj`),
bottom leg the identity on the shared full-`G` invariants row, and outer legs the
`kernel.map` / `cokernel.map` of the middle square
`unMixedCoinvProj_comp_unMixedVert`.  Mirrors
`ContinuousCohomology.normSnakeHom` (`NormSnakeDeflation.lean:151`). -/
-- blueprint.tex cf:tate-les-lc(i) (snake-input morphism U ⟶ M)
noncomputable def unMixedSnakeHomU (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj
      ⟶ unMixedSnakeInput A' A A'' i j hij hexact hmono U hsurj where
  f₀ := kernel.map (normVertUN A' A A'' i j hij hexact hmono U)
          (unMixedVert A' A A'' i j hij hexact hmono U)
          (unMixedCoinvProj A A'' j U) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unMixedCoinvProj_comp_unMixedVert A' A A'' i j hij hexact hmono U).symm)
  f₁ := unMixedCoinvProj A A'' j U
  f₂ := 𝟙 _
  f₃ := cokernel.map (normVertUN A' A A'' i j hij hexact hmono U)
          (unMixedVert A' A A'' i j hij hexact hmono U)
          (unMixedCoinvProj A A'' j U) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unMixedCoinvProj_comp_unMixedVert A' A A'' i j hij hexact hmono U).symm)
  comm₀₁ := by
    dsimp only [normSnakeInputUN, unMixedSnakeInput]
    exact kernel.lift_ι _ _ _
  comm₁₂ := by
    dsimp only [normSnakeInputUN, unMixedSnakeInput]
    rw [Category.comp_id]
    exact unMixedCoinvProj_comp_unMixedVert A' A A'' i j hij hexact hmono U
  comm₂₃ := by
    dsimp only [normSnakeInputUN, unMixedSnakeInput]
    exact (cokernel.π_desc _ _ _).symm

@[simp] lemma unMixedSnakeHomU_f₁ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₁
      = unMixedCoinvProj A A'' j U := rfl

@[simp] lemma unMixedSnakeHomU_f₂ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₂ = 𝟙 _ := rfl

lemma unMixedSnakeHomU_f₀ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₀
      = kernel.map (normVertUN A' A A'' i j hij hexact hmono U)
          (unMixedVert A' A A'' i j hij hexact hmono U)
          (unMixedCoinvProj A A'' j U) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unMixedCoinvProj_comp_unMixedVert A' A A'' i j hij hexact hmono U).symm) :=
  rfl

lemma unMixedSnakeHomU_f₃ (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₃
      = cokernel.map (normVertUN A' A A'' i j hij hexact hmono U)
          (unMixedVert A' A A'' i j hij hexact hmono U)
          (unMixedCoinvProj A A'' j U) (𝟙 _)
          (by rw [Category.comp_id]
              exact (unMixedCoinvProj_comp_unMixedVert A' A A'' i j hij hexact hmono U).symm) :=
  rfl

/-! ## The raw δ-naturality square -/

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares; the proof-valued `def` is kept
-- (precedent: `unMixedSnakeδ_naturality`, `TateLESBoundaryZeroSnakeMixedHom.lean`).
set_option linter.defProp false in
/-- **The raw δ-naturality square `U ⟶ M`.**  Applying
`ShortComplex.SnakeInput.naturality_δ` to `unMixedSnakeHomU`, the connecting map
`δ` of the bare `U`-snake `normSnakeInputUN` (`unSnakeδRaw`, `= (…).δ`), followed
by the cokernel-side outer leg `f₃.τ₁`, equals the kernel-side outer leg `f₀.τ₃`
followed by the connecting map `δ` of the mixed input `M` (`unMixedSnakeInput`).
This is the `U`-side companion of the `N ⟶ M` square (sibling `…-4-1-3`); the
transport to the honest `kernelBridgeNegOne`/presentation-iso form is the
follow-up child `…-4-1-2-1`.  The equation type is left INFERRED from
`naturality_δ` (mirroring `restrictedNormSnakeδ_naturalityQ`), so consumers rewrite
with this proof term directly (its statement is the square
`S₁.δ ≫ f.f₃.τ₁ = f.f₀.τ₃ ≫ S₂.δ`). -/
-- blueprint.tex cf:tate-les-lc(i) (raw δ-naturality square U ⟶ M)
noncomputable def unMixedSnakeδ_naturalityU (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :=
  ShortComplex.SnakeInput.naturality_δ (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj)

/-! ## The transported δ-naturality identity (part 2) -/

/-- **Transported δ-naturality identity `U ⟶ M`.**  The raw δ-naturality square
`unMixedSnakeδ_naturalityU` (`unSnakeδRaw ≫ f₃.τ₁ = f₀.τ₃ ≫ M.δ`) conjugated
through the `U`-side objectwise kernel/cokernel presentation isos `unSnakeL₀X₃Iso`
(source) / `unSnakeL₃X₁Iso` (target), so that the honest terminal connecting map
`unSnakeδ_U` (over the honest carriers `unSnakeSource A'' U` / `unSnakeTarget …`)
appears on the left, and the mixed-input connecting map `(unMixedSnakeInput …).δ`
on the right, intertwined by the two objectwise snake-morphism legs
`(unMixedSnakeHomU …).f₀.τ₃` (the `kernel.map` of the coinvariants projection `π`,
the `kernelBridgeNegOne` source bracket) and `(unMixedSnakeHomU …).f₃.τ₁` (the
`cokernel.map`; the cokernel-side conjugation, trivial on the shared full-`G`
invariants row because `f₂ = 𝟙`).

This is the `U`-side companion of the model
`ClassFieldTheory.restrictedNormSnakeδ_naturality_QLegTransport'` (honest
connecting map on the left, target `δ` on the right, intertwined by the outer
legs), and the `U`-side analogue of `tateδNegOne_seam`
(`CFT/ProfiniteCohomology/TateDeltaNegOneSeam.lean`).  Proved by unfolding
`unSnakeδ_U` into its conjugated form, cancelling the `unSnakeL₃X₁Iso` presentation
iso against its inverse, and rewriting the raw naturality square. -/
-- blueprint.tex cf:tate-les-lc(i) (transported δ-naturality identity U ⟶ M)
theorem unMixedSnakeδ_transportU (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)] (hsurj : UNNormImageSurjAt A A'' j U) :
    unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv
        ≫ (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₃.τ₁
      = (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).inv
        ≫ (unMixedSnakeHomU A' A A'' i j hij hexact hmono U hsurj).f₀.τ₃
        ≫ (unMixedSnakeInput A' A A'' i j hij hexact hmono U hsurj).δ := by
  -- The raw δ-naturality square, with `unSnakeδRaw = (normSnakeInputUN …).δ` folded.
  have h := unMixedSnakeδ_naturalityU A' A A'' i j hij hexact hmono U hsurj
  rw [show (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).δ
        = unSnakeδRaw A' A A'' i j hij hexact hmono U hsurj from rfl] at h
  -- Unfold `unSnakeδ_U` into `L₀X₃Iso.inv ≫ unSnakeδRaw ≫ L₃X₁Iso.hom`, cancel the
  -- `L₃X₁Iso.hom ≫ L₃X₁Iso.inv` presentation round-trip, then apply the raw square.
  unfold unSnakeδ_U
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h]

end ClassFieldTheory
