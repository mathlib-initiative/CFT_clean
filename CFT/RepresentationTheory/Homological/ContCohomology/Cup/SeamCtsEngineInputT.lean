/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Compat

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscSeamZeroRepr


/-!
# T-side engine-input datum for the seam cup δ-Leibniz (route-1-1-1)

blueprint.tex `profinite-cup:cts-delta`, `cf:tate-les-lc`(ii).

This module supplies the **T-side** half of the explicit cochain datum consumed by
the SES-free class-level engine `groupCohomology.tateCupOfDiagonal_delta_both_heart_class`
(`CFT/Cup/TateConnectingCochain.lean`), over `X_• = completeStandardComplex ℤ H`,
`H := G ⧸ (W : Subgroup G)` (finite, `instFintypeQuotientOpenNormal`), for the seam
cup δ-Leibniz discharge task `dual-5-3-1-1-6-1-1-2-3-2-route-1-1-1`.

Unlike the `S`-side, the `T`-sequence HAS a global trivializing `UT` with `W ≤ UT`,
so the `T`-layer short-exactness `hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT`
IS available and is used to produce the `b`-side cochain lift, exactly as
`profiniteLayerCup_delta_both_ses`
(`CFT/ProfiniteCup/CompatLayerDeltaBothSeamPosLC.lean`) does.

## Main declaration

`ContinuousCohomology.seamCtsEngineInputT` — for `T` short exact with a trivializing
`UT`, an open normal `W ≤ UT`, and `βfin ∈ H¹(Rep.quotientToInvariants T.X₃ W)`, it produces the
degree-`1`/`2` `completeStandardComplex ℤ (G ⧸ W)` cochain data
`(b_lift, b_conn, b'')` with the heart hypotheses `hgb`/`hfb`, the two cocycle
witnesses, and the two `tateCohomologyIsoLinearYonedaHomology.hom cl = homologyπ
(cyclesMk …)` bridges for
* `clB'' := (Ĥ¹ ≅ H¹).inv βfin` (the T-side βfin factor), and
* `clB_conn := (Ĥ² ≅ H²).inv ((finiteLayerConnectingNatTrans T … 1 _).app (op ⟨W,hWT⟩) βfin)`
  (the positive T-factor connecting map value).

These are precisely the `b_lift`/`b_conn`/`b''`/`hgb`/`hfb`/`hb''`/`hb_conn`/`hclB''`
/`hclB_conn` inputs of `tateCupOfDiagonal_delta_both_heart_class` at `p = 0`, `q = 1`.

## Construction

The `b`-side is built from the `T`-layer SES `hTWe`, mirroring
`exists_seamZeroRepr_layerDescent`
(`CFT/ProfiniteCup/CompatDeltaBothPosDiscSeamZeroRepr.lean`) at Tate degree `1`
(instead of the seam degree `0`): a degree-`1` cocycle `b''` representing `clB''`,
its lift `b_lift` along `g^W` (projectivity of `X_1`), and the connecting cochain
`b_conn` for `∂ b_lift` along the mono `f^W`.  The connecting bridge `hclB_conn`
is the finite-layer descent `deflLayerClass_eq_tateδ_of_deg` (at `n = 1`, `m = 2`)
combined with `finiteLayerConnecting_isoGroupCohomology` (`CFT/ProfiniteCup/Compat.lean`),
which identifies the layer connecting map with `tateδ hTWe 1` through the
comparison isomorphism `Ĥⁿ ≅ Hⁿ`.

Faithful to blueprint `profinite-cup:cts-delta` / `cf:tate-les-lc`(ii).  No new
`sorry`/`axiom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

section SeamCtsEngineInputT

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Element-level unfolding of the `forget₂ (ModuleCat ℤ) Ab` functor on a morphism. -/
private lemma forget₂Ab_applyT {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `Rep.quotientToInvariantsFunctor` on objects (Mathlib states no `_obj` lemma for it): the
`rfl` normalizer from the layer-SES spelling `(T.map (quotientToInvariantsFunctor W)).Xᵢ` to
`Rep.quotientToInvariants T.Xᵢ W`. -/
private lemma quotientToInvariantsFunctor_objT (X : Rep ℤ G) (V : Subgroup G) [V.Normal] :
    (Rep.quotientToInvariantsFunctor ℤ V).obj X = X.quotientToInvariants V := rfl

section CochainRepresentatives

variable {H : Type} [Group H] [Finite H]

-- `Fintype` out of `[Finite]`, the same `Fintype.ofFinite` datum `deflLayerClass` is stated with
-- (`CompatDeltaBothPosDiscStage2Pass.lean`); scoped to this section.
noncomputable local instance instFintypeOfFiniteSCEIT (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- `iCycles` undoes `cyclesMk` on the `homCochainComplex`, element-wise. -/
private lemma homCochainComplex_iCycles_cyclesMk (A : Rep ℤ H) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).next i = j) (b : (groupCohomology.homCochainComplex A).X i)
    (hb : (forget₂ (ModuleCat ℤ) Ab).map ((groupCohomology.homCochainComplex A).d i j) b = 0) :
    ((groupCohomology.homCochainComplex A).iCycles i).hom
      ((groupCohomology.homCochainComplex A).cyclesMk b j hij hb) = b := by
  simpa only [forget₂Ab_applyT] using (groupCohomology.homCochainComplex A).i_cyclesMk b j hij hb

/-- The differential of `homCochainComplex` is precomposition with the resolution
differential: `∂ u = (X).d j i ≫ u`. -/
private lemma homCochainComplex_d_hom_apply (A : Rep ℤ H) (i j : ℤ)
    (u : (groupCohomology.homCochainComplex A).X i) :
    ((groupCohomology.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- **Cocycle representatives of Tate classes.** Every class `cl ∈ Ĥⁱ(H, A)` is the layer
class `deflLayerClass A i b hb` of a `completeStandardComplex` cocycle `b`, and its image
under the comparison bridge `tateCohomologyIsoLinearYonedaHomology` is `⟦b⟧`. -/
private lemma exists_deflLayerClass_eq (A : Rep ℤ H) (i : ℤ) (cl : tateCohomology A i) :
    ∃ (b : (completeStandardComplex ℤ H).X i ⟶ A)
      (hb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex A).d i (i + 1)) b = 0),
      (completeStandardComplex ℤ H).d (i + 1) i ≫ b = 0
      ∧ (groupCohomology.tateCohomologyIsoLinearYonedaHomology A i).hom.hom cl
          = ((groupCohomology.homCochainComplex A).homologyπ i).hom
              ((groupCohomology.homCochainComplex A).cyclesMk b (i + 1) (by simp) hb)
      ∧ deflLayerClass A i b hb = cl := by
  obtain ⟨za, hza⟩ := (ModuleCat.epi_iff_surjective
    ((groupCohomology.homCochainComplex A).homologyπ i)).mp inferInstance
    ((groupCohomology.tateCohomologyIsoLinearYonedaHomology A i).hom.hom cl)
  set b : (completeStandardComplex ℤ H).X i ⟶ A :=
    ((groupCohomology.homCochainComplex A).iCycles i).hom za with hbdef
  have hbcocy : (completeStandardComplex ℤ H).d (i + 1) i ≫ b = 0 := by
    have h := congr($((groupCohomology.homCochainComplex A).iCycles_d i (i + 1)) za)
    simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d,
      ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    exact h
  have hcb := deflLayer_forget₂_cocycle A i b hbcocy
  have hzamk : (groupCohomology.homCochainComplex A).cyclesMk b (i + 1) (by simp) hcb = za :=
    (ModuleCat.mono_iff_injective ((groupCohomology.homCochainComplex A).iCycles i)).mp
      inferInstance
      (homCochainComplex_iCycles_cyclesMk A i (i + 1) (by simp) b hcb)
  have hcl : (groupCohomology.tateCohomologyIsoLinearYonedaHomology A i).hom.hom cl
      = ((groupCohomology.homCochainComplex A).homologyπ i).hom
          ((groupCohomology.homCochainComplex A).cyclesMk b (i + 1) (by simp) hcb) := by
    rw [hzamk]; exact hza.symm
  refine ⟨b, hcb, hbcocy, hcl, ?_⟩
  rw [deflLayerClass, ← hcl]
  exact ModuleCat.inv_hom_apply _ cl

end CochainRepresentatives

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Connecting-map ↔ Tate-δ degree-cast identity** (T-side), the element-level form of
`finiteLayerConnecting_isoGroupCohomology` at `n = 1`: the finite-layer connecting map
on `βfin`, transported to `Ĥ²` via `(Ĥ² ≅ H²).inv`, equals `tateδ (layerShortExact …) 1`
applied to `(Ĥ¹ ≅ H¹).inv βfin`, modulo the `n.toNat`/literal degree casts.

This is the residual comparison-iso/`eqToHom` degree-cast bookkeeping isolated from
`seamCtsEngineInputT`: the surrounding datum (the SES `b`-side cochain lift, the
descent `deflLayerClass_eq_tateδ_of_deg`, and the `βfin` bridge) is fully
machine-checked; only this cast identity between `(1+1).toNat` and the literal `2`
(a dependent-position rewrite) remains.  It follows from
`finiteLayerConnecting_isoGroupCohomology` (giving the `(Ĥ≅H).inv ≫ … ≫ tateδ ≫ … ≫
(Ĥ≅H).hom` form) plus `isoGroupCohomology_hom_eqToHom_congr` to normalise the degree
casts, exactly as `profiniteLayerCup_delta_both_ses`'s `appT_eq` does. -/
-- blueprint.tex cf:tate-les-lc(ii)
-- Proof length (~60 lines): necessary as written — the bulk is the *statements* of the
-- intermediate morphism identities (`change`, `appT_eq`, `hmor`), which must spell out the
-- `eqToHom` degree casts between `(1 + 1).toNat`/`(1).toNat` and the literals; the tactic
-- steps are one `set δ'` (the single crossing of the statement-level
-- `(T.map (quotientToInvariantsFunctor W)).Xᵢ` / `Rep.quotientToInvariants T.Xᵢ W` seam, see
-- `dashboard/annotations.json`) and a few `rw`/`dsimp only`/`simp only` lines. No general lemma
-- to extract beyond
-- `finiteLayerConnecting_isoGroupCohomology` itself (this lemma *is* its literal-degree form);
-- the strategy (solve the bridge for the layer map, cancel the round trips) is direct.
lemma seamCtsEngineInputT_connCast
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (W : OpenNormalSubgroup G) (hWT : (W : Subgroup G) ≤ (UT : Subgroup G))
    (βfin : groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1) :
    (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
        (by norm_num : ((2 : ℕ) : ℤ) = 2))).hom
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2).inv.hom
        (((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
            (Opposite.op ⟨W, hWT⟩)).hom βfin))
    = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) 1).hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
            (by norm_num : ((1 : ℕ) : ℤ) = 1))).hom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1).inv.hom βfin)) := by
  have : NeZero (1 : ℤ).toNat := ⟨by norm_num⟩
  have : NeZero ((1 : ℤ) + 1).toNat := ⟨by norm_num⟩
  -- Restate the goal with the connecting-map/comparison degrees in the `toNat` form
  -- produced by `finiteLayerConnecting_isoGroupCohomology` (defeq to the literal `2`/`1`
  -- degrees; `NeZero` is a `Prop`, and `eqToHom` is proof-irrelevant, so this is a `change`).
  change (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
        (by norm_num : (((1 + 1 : ℤ).toNat : ℤ)) = (1 + 1 : ℤ)))).hom
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (1 + 1 : ℤ).toNat).inv.hom
        (((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
            (Opposite.op ⟨W, hWT⟩)).hom βfin))
    = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) 1).hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
            (by norm_num : (((1 : ℤ).toNat : ℤ)) = (1 : ℤ)))).hom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (1 : ℤ).toNat).inv.hom βfin))
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  -- Fold the boundary once: `δ'` is the layer Tate connecting map with its (co)domain spelled
  -- over `Rep.quotientToInvariants T.Xᵢ W` rather than
  -- `(T.map (quotientToInvariantsFunctor W)).Xᵢ`.
  set δ' : tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1 ⟶
      tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (1 + 1) :=
    TateCohomology.δ hTWe 1 with hδ'
  -- The mathematical content: the finite-layer connecting map is `tateδ` conjugated by the
  -- comparison iso `Ĥ ≅ H` (`finiteLayerConnecting_isoGroupCohomology`).
  have brT := finiteLayerConnecting_isoGroupCohomology T hT UT hT₁ hT₂ hT₃ (1 : ℤ) (by norm_num)
    W hWT
  rw [← hδ'] at brT
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃, quotientToInvariantsFunctor_objT] at brT
  -- Solve the bridge for the layer connecting map (the `appT_eq` form of
  -- `profiniteLayerCup_delta_both_ses`).
  have appT_eq :
      (finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
            (Opposite.op ⟨W, hWT⟩)
        = (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (1 : ℤ).toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
              (Int.toNat_of_nonneg (show (0 : ℤ) ≤ 1 by norm_num))) ≫
              δ' ≫
                eqToHom (show tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      (1 + 1)
                    = tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                        (((1 + 1 : ℤ)).toNat : ℤ) by
                  rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ 1 + 1 by norm_num)]) ≫
                  (TateCohomology.tateCohomologyIsoGroupCohomology
                    (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (1 + 1 : ℤ).toNat).hom := by
    rw [Iso.eq_inv_comp, ← brT]
    simp only [eqToHom_refl, Category.id_comp]
  -- Substitute and cancel the two matched comparison-iso round trips / degree casts at
  -- the morphism level, then apply to `βfin`.
  have hmor :
      (finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
            (Opposite.op ⟨W, hWT⟩) ≫
          (TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
            (1 + 1 : ℤ).toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
              (by norm_num : (((1 + 1 : ℤ).toNat : ℤ)) = (1 + 1 : ℤ)))
        = (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (1 : ℤ).toNat).inv ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
              (by norm_num : (((1 : ℤ).toNat : ℤ)) = (1 : ℤ))) ≫
              δ' := by
    rw [appT_eq]
    simp only [Category.assoc, Iso.hom_inv_id, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  exact congrArg (fun m => (ModuleCat.Hom.hom m) βfin) hmor

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **T-side engine-input datum** for `tateCupOfDiagonal_delta_both_heart_class`
(`profinite-cup:cts-delta`, `cf:tate-les-lc`(ii)).

For `T` short exact with global trivializing `UT`, an open normal `W ≤ UT`, and
`βfin ∈ H¹(Rep.quotientToInvariants T.X₃ W)`, there is degree-`1`/`2`
`completeStandardComplex ℤ (G ⧸ W)`
cochain data `(b_lift, b_conn, b'')` with the heart hypotheses `hgb`/`hfb`, cocycle
witnesses `hb''`/`hb_conn`, and the two comparison-bridge identities feeding the
SES-free engine at `p = 0`, `q = 1`:

* `hclB''` bridging `clB'' = (Ĥ¹ ≅ H¹).inv βfin` to `⟦b''⟧`;
* `hclB_conn` bridging `clB_conn = (Ĥ² ≅ H²).inv ((finiteLayerConnecting T … 1) βfin)`
  to `⟦b_conn⟧`.

The statement itself mixes the two spellings of the finite-layer objects,
`Rep.quotientToInvariants T.Xᵢ W` and `(T.map (quotientToInvariantsFunctor W)).Xᵢ` (Mathlib's
plain `Rep.quotientToInvariantsFunctor`/`ShortComplex.map`; no CFT definition in between), so the
proof crosses that boundary at the steps that feed `hSA`-typed data (`epi_g`/`mono_f`, the
`deflLayerClass_eq_tateδ_of_deg` side goals, `seamCtsEngineInputT_connCast`) into the
`Rep.quotientToInvariants`-typed goal; see the `::upstream::` entry in `dashboard/annotations.json`.

blueprint.tex profinite-cup:cts-delta, cf:tate-les-lc(ii) -/
-- Proof length (~80 lines): the cocycle-representative step was extracted
-- (`exists_deflLayerClass_eq`, with the `homCochainComplex` helpers `_iCycles_cyclesMk` /
-- `_d_hom_apply`). What remains is the construction of the witnesses themselves — the
-- projective lift `b_lift`, the pull-back `b_conn` along the mono `f^W`, their cocycle
-- conditions and the finite-layer descent `deflLayerClass_eq_tateδ_of_deg` — each a few
-- lines, but their statements are long because the coefficients are spelled
-- `Rep.quotientToInvariants T.Xᵢ W`. Not circular; the remaining steps are specific to
-- this datum.
theorem seamCtsEngineInputT
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (W : OpenNormalSubgroup G) (hWT : (W : Subgroup G) ≤ (UT : Subgroup G))
    (βfin : groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1) :
    ∃ (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 2
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
      (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
      (hb'' : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 1 (1 + 1)) b'' = 0)
      (hb_conn : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 2 (2 + 1)) b_conn = 0),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b''
      ∧ b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 2 1 ≫ b_lift
      ∧ (groupCohomology.tateCohomologyIsoLinearYonedaHomology
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1).hom.hom
            ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
                (by norm_num : ((1 : ℕ) : ℤ) = 1))).hom
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1).inv.hom βfin))
          = ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).homologyπ 1).hom
              ((groupCohomology.homCochainComplex
                  (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
                b'' (1 + 1) (by simp) hb'')
      ∧ (groupCohomology.tateCohomologyIsoLinearYonedaHomology
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2).hom.hom
            ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
                (by norm_num : ((2 : ℕ) : ℤ) = 2))).hom
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2).inv.hom
                (((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
                    (Opposite.op ⟨W, hWT⟩)).hom βfin)))
          = ((groupCohomology.homCochainComplex
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).homologyπ 2).hom
              ((groupCohomology.homCochainComplex
                  (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).cyclesMk
                b_conn (2 + 1) (by simp) hb_conn) := by
  classical
  have : (W : Subgroup G).Normal := W.isNormal'
  set hSA := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT with hSAdef
  have : Epi (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)) := hSA.epi_g
  have : Mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) := hSA.mono_f
  -- The target Tate class of `βfin` at ℤ-degree `1`.
  set clB'' : tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1 :=
    (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
        (by norm_num : ((1 : ℕ) : ℤ) = 1))).hom
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1).inv.hom βfin) with hclB''def
  -- Represent `clB''` by a degree-`1` cocycle `b''` (`hclB''`: its bridge is `⟦b''⟧`).
  obtain ⟨b'', hcb'', hb''cocy, hclB'', hd1⟩ :=
    exists_deflLayerClass_eq (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1 clB''
  -- `b_lift`: lift `b''` along `g^W` (projectivity of `X_1`).
  set b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
      ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G) :=
    Projective.factorThru b'' (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)) with hbliftdef
  have hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' :=
    Projective.factorThru_comp b'' (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
  set dbl : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 2
      ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G) :=
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 2 1 ≫ b_lift with hdbldef
  have hdblg : dbl ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = 0 := by
    rw [hdbldef, Category.assoc, hbg]; exact hb''cocy
  -- `b_conn`: pull `∂ b_lift` back along the mono `f^W`.
  set b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 2
      ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G) :=
    hSA.exact.liftFromProjective dbl hdblg with hbconndef
  have hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 2 1 ≫ b_lift :=
    hSA.exact.liftFromProjective_comp dbl hdblg
  have hbconncocy :
      (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (2 + 1) 2 ≫ b_conn = 0 := by
    have hchain : ((completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (2 + 1) 2
        ≫ b_conn) ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G) = 0 := by
      rw [Category.assoc, hbf, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).1
      (hchain.trans zero_comp.symm)
  have hcb : (forget₂ (ModuleCat ℤ) Ab).map
      ((groupCohomology.homCochainComplex
          (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 2 (2 + 1)) b_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2 _ hbconncocy
  -- Finite-layer descent: `deflLayerClass B₁ 2 b_conn = tateδ hSA 1 (deflLayerClass B₃ 1 b'')`.
  have hd2 : deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2 b_conn hcb
      = (TateCohomology.δ hSA 1).hom
          (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1 b'' hcb'') := by
    refine deflLayerClass_eq_tateδ_of_deg (H := G ⧸ (W : Subgroup G)) hSA 1 2 (by norm_num)
      ((groupCohomology.homCochainComplex
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk b'' (1 + 1) (by simp)
        hcb'')
      (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 1 b'' hcb'')
      b_lift b_conn ?_ ?_ ?_ ?_ hcb
    · rw [hd1]; exact hclB''
    · exact (groupCohomology.homCochainComplexMap_f_hom_apply _ 1 b_lift).trans
        (hbg.trans (homCochainComplex_iCycles_cyclesMk _ 1 _ _ b'' hcb'').symm)
    · exact (groupCohomology.homCochainComplexMap_f_hom_apply _ 2 b_conn).trans
        (hbf.trans (homCochainComplex_d_hom_apply _ 1 2 b_lift).symm)
    · exact (homCochainComplex_d_hom_apply _ 2 _ b_conn).trans hbconncocy
  -- Assemble the two comparison-bridge conjuncts.
  refine ⟨b_lift, b_conn, b'', hcb'', hcb, hbg, hbf, hclB'', ?_⟩
  -- Reduce the `clB_conn` bridge to `hclB''` via the descent `hd2`/`hd1` and the
  -- finite-layer connecting-map degree-cast identity `seamCtsEngineInputT_connCast`.
  have hconn_class :
      (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
          (by norm_num : ((2 : ℕ) : ℤ) = 2))).hom
        ((TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2).inv.hom
          (((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ 1 (by norm_num)).app
              (Opposite.op ⟨W, hWT⟩)).hom βfin))
      = deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 2 b_conn hcb := by
    rw [hd2, hd1]
    exact seamCtsEngineInputT_connCast T hT UT hT₁ hT₂ hT₃ W hWT βfin
  -- Finish: the bridge of `clB_conn` is `⟦b_conn⟧`.
  rw [hconn_class]
  exact ModuleCat.hom_inv_apply _ _

end SeamCtsEngineInputT

end ContinuousCohomology
