/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosLayerCoproj

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerAgreementDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationDelta


/-!
# Reconciling the two positive-degree profinite Tate connecting maps

Task `dual-4-4-les-packaging-1-2-3-1`.

The positive-degree profinite Tate connecting map `Ĥⁿ(G,A'') ⟶ Ĥⁿ⁺¹(G,A')`
(`n ≥ 1`) admits two constructions that the `dual-4-4` δ-rung must bridge:

* `tateProfiniteδPosDisc` (`CFT/ProfiniteCohomology/TatePositiveExact.lean`) —
  the forgotten-continuous-cochain connecting map, defined via
  `tateProfiniteForgottenContIso` + the continuous-cochain connecting map
  `ContinuousCohomology.δ`, needing only discreteness of the three terms;
* `tateProfiniteδPos` (`CFT/ProfiniteCohomology/TateLES.lean`) — the
  finite-layer / universal-norm connecting map, `colimMap` of the finite-layer
  ordinary group-cohomology connecting maps conjugated by the inflation-colimit
  finality isos, needing a trivializing `U₀ : OpenNormalSubgroup G`.

Both are *the* connecting map of the same Tate long exact sequence in positive
degree, so they coincide.  This file proves that identification.

## Reduction

`tateProfinite S.X₃ n` (for `n ≥ 1`) is the inflation colimit
`colimit (finiteLayerSystem S.X₃ n.toNat)`
(`tateProfinite_of_pos`), computed already on the *trivializing subsystem*
`{V ≤ U₀}` (`trivializingIncl_op_final`).  Two maps out of it agree iff they
agree after every colimit coprojection `tateProfiniteι S.X₃ n U` with `U ≤ U₀`
(colimit joint-epicness through the finality iso).  The right-hand side peels via
the landed `tateProfiniteι_comp_δPos`; the left-hand side peel of the
continuous-cochain δ — the genuine remaining content — is isolated as
`tateProfiniteι_comp_δPosDisc` and deferred to a proof child.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology
open ContinuousCohomology

namespace ContinuousCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] in
/-- `Rep.quotientToInvariantsFunctor` on objects (Mathlib states no `_obj` lemma for it). -/
private lemma quotientToInvariantsFunctor_obj' (X : Rep ℤ G) (V : Subgroup G) [V.Normal] :
    (Rep.quotientToInvariantsFunctor ℤ V).obj X = X.quotientToInvariants V := rfl

omit [TotallyDisconnectedSpace G] in
-- `respectTransparency false`: the finite-layer connecting map `groupCohomology.δ hSQ` has
-- (co)domain `groupCohomology (S.map (quotientToInvariantsFunctor V)).Xᵢ _`, while
-- `layerContAgreementIso` / `forgottenContCohomologyObjIso` are stated over
-- `Rep.quotientToInvariants S.Xᵢ V`; composing them crosses the Mathlib definitions
-- `ShortComplex.map` / `Rep.quotientToInvariantsFunctor` (no CFT definition is unfolded).
-- Without the option the reassociation below times out at `whnf` (measured, 200000).
-- See dashboard/annotations.json.
set_option backward.isDefEq.respectTransparency false in
/-- **Reduced per-layer identity** behind the colimit peels of `tateProfiniteδPosDisc`
(whole-group vocabulary, native degrees `p, p+1`): the continuous-inflation source leg
followed by the continuous connecting map equals the finite-layer connecting map
`groupCohomology.δ hSQ` followed by the continuous-inflation target leg.  Proved from the
middle square `continuousInf_comm_δ_gen` and the finite-layer δ-agreement lemma
`layerContAgreementIso_groupCohomologyδ_eq_contδ_gen`, cancelling the shared
`relInvariantsDiscreteModelIso` / `forgottenContCohomologyObjIso` conjugations. -/
private lemma tateProfiniteδPosDisc_red
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact) (hd₂ : IsDiscrete S.X₂)
    (V : OpenNormalSubgroup G)
    (hSQ : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G))).ShortExact)
    (hQ2 : IsDiscrete (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G))).X₂)
    (p j : ℕ) (hpj : p + 1 = j) :
    (layerContAgreementIso S.X₃ V p).inv ≫
          (forgetTopModuleCat ℤ).map (continuousInf (discreteModel S.X₃) p (V : Subgroup G)) ≫
          (forgottenContCohomologyObjIso p S.X₃).inv ≫
          δ hSE hd₂ p j hpj
      = groupCohomology.δ hSQ p j hpj ≫
          (layerContAgreementIso S.X₁ V j).inv ≫
          (forgetTopModuleCat ℤ).map
            (continuousInf (discreteModel S.X₁) j (V : Subgroup G)) ≫
          (forgottenContCohomologyObjIso j S.X₁).inv := by
  subst hpj
  -- Middle square: continuous inflation is δ-natural across `G ↠ G⧸V`.
  have comm := continuousInf_comm_δ_gen (k := ℤ) V S hSQ hQ2 hSE hd₂ p
  -- Finite-layer group-cohomology δ = continuous layer δ (agreement isos).
  have agree := layerContAgreementIso_groupCohomologyδ_eq_contδ_gen (k := ℤ) S V p hSQ hQ2
  have hR : ∀ {Z} (h : _ ⟶ Z),
      (forgetTopModuleCat ℤ).map ((ContinuousCohomology.functor ℤ _ (p + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (V : Subgroup G)).hom) ≫
        (forgetTopModuleCat ℤ).map ((ContinuousCohomology.functor ℤ _ (p + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (V : Subgroup G)).inv) ≫ h = h := by
    intro Z h
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- Substitute `agree` into the middle square and cancel the target-side round trips.
  rw [← agree] at comm
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, quotientToInvariantsFunctor_obj']
    at comm ⊢
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc, hR] at comm
  -- Cancel the shared source-side prefix.
  rw [← cancel_epi ((forgottenContCohomologyObjIso p
      (S.X₃.quotientToInvariants (V : Subgroup G))).hom ≫
    (forgetTopModuleCat ℤ).map ((ContinuousCohomology.functor ℤ _ p).map
      (relInvariantsDiscreteModelIso S.X₃ (V : Subgroup G)).inv) ≫
    (layerContAgreementIso S.X₃ V p).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact comm.symm

-- `respectTransparency false`: the statement itself composes `groupCohomology.δ hSQ`
-- (codomain over `(S.map (quotientToInvariantsFunctor V)).X₁`) with `tateProfiniteι S.X₁ _ _ V`
-- (domain over `Rep.quotientToInvariants S.X₁ V`), which is type-correct only by unfolding
-- Mathlib's `Rep.quotientToInvariantsFunctor`/`ShortComplex.map`. See dashboard/annotations.json.
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36);
-- seal retired.
/-- **UD-free (level-compact) colimit-peel of the discrete positive-degree profinite
connecting map.**  The layer-native form of the colimit peel `tateProfiniteι_comp_δPosDisc` (below):
instead of deriving the `V`-invariants layer short-exact sequence from a *global*
trivializing subgroup `U₀` (via `layerShortExact`, which requires `IsFixedBy S.Xᵢ U₀`
on all three terms), it takes the layer SES
`hSQ : (S.map (quotientToInvariantsFunctor V)).ShortExact` **directly** as a hypothesis.

For an open normal `V`, the level-`V` inflation coprojection `tateProfiniteι S.X₃ n V`
(`n ≥ 1`) composed with the forgotten-continuous-cochain connecting map
`tateProfiniteδPosDisc` equals the *finite-group ordinary connecting map*
`groupCohomology.δ hSQ` of the `V`-layer sequence, followed by the level-`V`
coprojection into the target `tateProfiniteι S.X₁ (n+1) V`.

This is exactly the per-layer peel needed for a merely level-compact (non-finite-level)
sequence — such as the dual sequence `groupCohomology.dualSC SA C` for a level-compact `C`, for
which no global `U₀` fixing the dual objects `Hom(-,C)` exists.  The layer SES `hSQ`
at each cofinal `V` is then supplied by the level-compact universal-norm layer
short-exactness (from `UNNormImageSurjAt` / `hLCsurj`), never from a global `U₀`.

`tateProfiniteι_comp_δPosDisc` is the special case `hSQ := layerShortExact … U₀ … V`
(the `finiteLayerConnectingNatTrans`-`.app` is *defined* as that same
`groupCohomology.δ` of `layerShortExact`). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (UD-free colimit peel of `tateProfiniteδPosDisc`)
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (level-compact layer SES from UN-surjectivity)
lemma tateProfiniteι_comp_δPosDisc_layer
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (n : ℤ) (hn : 1 ≤ n) (V : OpenNormalSubgroup G)
    (hSQ : (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G))).ShortExact) :
    tateProfiniteι S.X₃ n (by omega) V ≫ tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn =
      groupCohomology.δ hSQ n.toNat (n + 1).toNat (by omega) ≫
        tateProfiniteι S.X₁ (n + 1) (by omega) V := by
  have : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.toOpenSubgroup.isOpen
  have hQ2 : IsDiscrete
      (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V : Subgroup G))).X₂ :=
    fun _ => isOpen_discrete _
  -- **Assembly**: peel the two endpoint bridges (`tateProfiniteι_comp_forgottenContIso`),
  -- cancel the shared endpoint iso, and close with the reduced identity.
  rw [tateProfiniteδPosDisc,
    reassoc_of% (tateProfiniteι_comp_forgottenContIso S.X₃ hd₃ n hn (by omega) V),
    ← cancel_mono (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    tateProfiniteι_comp_forgottenContIso S.X₁ hd₁ (n + 1) (by omega) (by omega) V]
  exact tateProfiniteδPosDisc_red S hSE hd₂ V hSQ hQ2 n.toNat (n + 1).toNat (by omega)

/-- **Colimit-peel of the discrete positive-degree profinite connecting map.**
The level-`U` inflation coprojection `tateProfiniteι S.X₃ n U` (for open normal
`U ≤ U₀`, `U₀` trivializing) composed with the forgotten-continuous-cochain
connecting map `tateProfiniteδPosDisc` equals the level-`U` finite-group ordinary
connecting map (the `⟨U, hU⟩`-component of `finiteLayerConnectingNatTrans`)
followed by the level-`U` coprojection into the target `tateProfiniteι S.X₁ (n+1) U`.

This is the special case `hSQ := layerShortExact … U₀ … U` of
`tateProfiniteι_comp_δPosDisc_layer`, and the discrete-side analogue of the landed
`tateProfiniteι_comp_δPos`; it is the genuine content of the reconciliation of the two
positive-degree connecting maps: identifying the continuous-cochain snake presentation
(`tateProfiniteForgottenContIso` + `ContinuousCohomology.δ`) with the
finite-layer ordinary group-cohomology connecting map at each layer. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (colimit peel of `tateProfiniteδPosDisc`)
lemma tateProfiniteι_comp_δPosDisc
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (n : ℤ) (hn : 1 ≤ n) (U : OpenNormalSubgroup G) (hU : U ≤ U₀) :
    tateProfiniteι S.X₃ n (by omega) U ≫ tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn =
      (finiteLayerConnectingNatTrans S hSE U₀ h₁ h₂ h₃ n hn).app (Opposite.op ⟨U, hU⟩) ≫
        tateProfiniteι S.X₁ (n + 1) (by omega) U :=
  tateProfiniteι_comp_δPosDisc_layer S hSE hd₁ hd₂ hd₃ n hn U
    (layerShortExact S hSE U₀ h₁ h₂ h₃ U hU)

/-- **Reconciliation of the two positive-degree profinite Tate connecting maps.**
For a short exact sequence `S : 0 → A' → A → A'' → 0` of *discrete* `Rep ℤ G`
modules, any trivializing `U₀ : OpenNormalSubgroup G`, and `n ≥ 1`, the
forgotten-continuous-cochain connecting map `tateProfiniteδPosDisc` coincides with
the finite-layer / universal-norm connecting map `tateProfiniteδPos`
(`= tateProfiniteδ` on `n ≥ 1` via `tateProfiniteδ_pos`).

Both are the positive-degree connecting map of the same Tate long exact sequence,
hence `U₀`-independent.  Proved by colimit joint-epicness: `tateProfinite S.X₃ n`
is the inflation colimit computed already over the trivializing subsystem
(`trivializingIncl_op_final`), so the equality follows from the two per-layer
peels `tateProfiniteι_comp_δPosDisc` and `tateProfiniteι_comp_δPos`, which land on
the same finite-layer connecting map. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (δ presentations agree)
theorem tateProfiniteδPosDisc_eq_δPos
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn
      = tateProfiniteδPos S hSE U₀ h₁ h₂ h₃ n hn := by
  have hn0 : ¬ n ≤ 0 := by omega
  -- Per-layer agreement: both peels land on the same finite-layer connecting map.
  have key : ∀ (U : OpenNormalSubgroup G) (hU : U ≤ U₀),
      tateProfiniteι S.X₃ n hn0 U ≫ tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn
        = tateProfiniteι S.X₃ n hn0 U ≫ tateProfiniteδPos S hSE U₀ h₁ h₂ h₃ n hn := by
    intro U hU
    rw [tateProfiniteι_comp_δPosDisc S hSE hd₁ hd₂ hd₃ U₀ h₁ h₂ h₃ n hn U hU,
      tateProfiniteι_comp_δPos S hSE U₀ h₁ h₂ h₃ n hn U hU]
  -- Colimit joint-epicness: reduce to the per-layer statement on the trivializing
  -- subsystem `{V ≤ U₀}` (final in `(OpenNormalSubgroup G)ᵒᵖ`).
  set F₃ := finiteLayerSystem S.X₃ n.toNat with hF₃
  set L := (trivializingIncl U₀).op with hL
  set E : (colimit F₃ : ModuleCat ℤ) ⟶ tateProfinite S.X₃ n :=
    eqToHom (tateProfinite_of_pos S.X₃ n hn0).symm with hE
  rw [← cancel_epi E]
  rw [← cancel_epi (colimit.pre F₃ L)]
  apply colimit.hom_ext
  intro j
  obtain ⟨x⟩ := j
  obtain ⟨W, hW⟩ := x
  -- `colimit.ι (L ⋙ F₃) (op ⟨W,hW⟩) ≫ colimit.pre F₃ L ≫ E = tateProfiniteι S.X₃ n hn0 W`.
  have hstep : colimit.ι (L ⋙ F₃) (Opposite.op ⟨W, hW⟩) ≫ colimit.pre F₃ L ≫ E
      = tateProfiniteι S.X₃ n hn0 W := by
    rw [← Category.assoc, colimit.ι_pre]
    rfl
  simp only [reassoc_of% hstep]
  exact key W hW

end ContinuousCohomology
