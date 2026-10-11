/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2NegFactor


/-!
# Seam route-(1): degree-`0` level-`W` seam representative + finite-layer descent

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cohom:tate-les`
(seam) / `cup:tate`.

This is the seam (Tate degree-`0`) analog of the negative-side representative
machinery (`exists_Brepr_commonLayer` + `Stage1Output`, fused with the
finite-layer descent `negConn_layer_eq_tateδ`) that lives in
`CompatDeltaBothPosDiscStage1.lean` / `CompatDeltaBothPosDiscStage2NegFactor.lean`.
It is the bulk building block `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-1-1-2` of the
seam route-(1) task `…-4-3-1-1`.

## Deliverable

For `T : ShortComplex (Rep ℤ G)` short exact with trivializing `UT`, and a class
`α : tateProfinite T.X₃ 0`, produce (existentially over an open normal `W ≤ UT`)
level-`W` continuous-cochain data over `completeStandardComplex ℤ (G ⧸ W)`:

* `b'' : X_0 ⟶ Rep.quotientToInvariants T.X₃ W` — a `homCochainComplex`-cocycle in degree `0`
  representing the layer projection `(tateProfiniteπ T.X₃ 0 le_rfl W).hom α`;
* `b_lift : X_0 ⟶ Rep.quotientToInvariants T.X₂ W` with `b_lift ≫ g^W = b''`;
* `b_conn : X_1 ⟶ Rep.quotientToInvariants T.X₁ W` with `b_conn ≫ f^W = ∂ b_lift`;

together with:

1. **`class(b'') = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α`** — the layer-`W`
   `Ĥ⁰` class identification;
2. **finite-layer descent**
   `deflLayerClass (Rep.quotientToInvariants T.X₁ W) 1 b_conn hcb
        = (tateδ (layerShortExact T … W hWU) 0).hom (class b'')`
   — the seam analog of `negConn_layer_eq_tateδ`, obtained by REUSING the
   degree-generic descent core `deflLayerClass_eq_tateδ_of` at `n = 0`.

## Elaboration note (degree normal form, `tasks/sources/ELABORATION.md` technique 9)

`deflLayerClass A (0 + 1) u` for a morphism-typed cochain `u : X_1 ⟶ A` forces an
`isDefEq` that unfolds `((homCochainComplex A).X (0 + 1))` to the hom-type; that
check *diverges* at the closed index `0 + 1` (measured: times out at 200k, returns
a spurious mismatch at 4M), while at the **literal** index `1` it is a cheap `rfl`.
So we (a) state the descent at literal degree `1`, and (b) route the degree-generic
core `deflLayerClass_eq_tateδ_of` (whose conclusion is at `n + 1`) through the
wrapper `deflLayerClass_eq_tateδ_of_deg`, which is proven for a *symbolic* `n`
(where `n + 1` stays neutral and cheap) and *applied* at `n = 0`, `m = 1` — so the
closed `0 + 1` never reaches the elaborator's `isDefEq` against a morphism type.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β).  No new `sorry`/`axiom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

/-- Element-level unfolding of the `forget₂ (ModuleCat ℤ) Ab` functor on a morphism
(a local copy of the private helper in `groupCohomology.HomComplexConnecting`). -/
private lemma forget₂Ab_apply' {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

section DegNormalForm

-- Route P (p15-finite-refactor-7): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- `Fintype` out of `[Finite]`: `port-source` carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCDBPSZR (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

omit [DecidableEq H] in
/-- **Degree-normal-form wrapper for `deflLayerClass_eq_tateδ_of`** (ELABORATION
technique 9).  Identical to `deflLayerClass_eq_tateδ_of` but with the output degree
carried by an explicit parameter `m` and `hm : n + 1 = m`.  Proven for a symbolic
`n` (so `n + 1` never reduces during `subst`), it can be *applied* at a literal
output degree `m` (e.g. `n = 0`, `m = 1`) without forcing the divergent
`isDefEq` on the closed index `0 + 1` against a morphism-typed cochain. -/
-- blueprint.tex cup:tate (proof) — degree-normalized restatement of the descent core
theorem deflLayerClass_eq_tateδ_of_deg {SA : ShortComplex (Rep ℤ H)} (hSA : SA.ShortExact)
    (n m : ℤ) (hm : n + 1 = m) (za : (groupCohomology.homCochainComplex SA.X₃).cycles n)
    (α : tateCohomology SA.X₃ n)
    (a_lift : (groupCohomology.homCochainComplex SA.X₂).X n)
    (a_conn : (groupCohomology.homCochainComplex SA.X₁).X m)
    (hαclass : (groupCohomology.tateCohomologyIsoLinearYonedaHomology SA.X₃ n).hom.hom α
        = ((groupCohomology.homCochainComplex SA.X₃).homologyπ n).hom za)
    (hlift : ((groupCohomology.homCochainComplexMap SA.g).f n).hom a_lift
        = ((groupCohomology.homCochainComplex SA.X₃).iCycles n).hom za)
    (hconn : ((groupCohomology.homCochainComplexMap SA.f).f m).hom a_conn
        = ((groupCohomology.homCochainComplex SA.X₂).d n m).hom a_lift)
    (hcoc : ((groupCohomology.homCochainComplex SA.X₁).d m (n + 2)).hom a_conn = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex SA.X₁).d m (m + 1)) a_conn = 0) :
    deflLayerClass SA.X₁ m a_conn hcb
      = hm ▸ (TateCohomology.δ hSA n).hom α := by
  subst hm
  exact deflLayerClass_eq_tateδ_of hSA n za α a_lift a_conn hαclass hlift hconn hcoc hcb

omit [DecidableEq H] in
-- `linearYonedaObj` carrier seam: the cochains are morphisms `X_n ⟶ A` fed to `cyclesMk` and
-- `homCochainComplexMap` on `(homCochainComplex A).X n` (BUMP.md A.1 translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-`0` snake data computes `tateδ`.**  For a short exact sequence `SA` of
`H`-modules, a degree-`0` cocycle `b'' : X_0 ⟶ SA.X₃`, a lift `b_lift` of `b''` along `SA.g`
and a connecting cochain `b_conn : X_1 ⟶ SA.X₁` of `∂ b_lift` along `SA.f` (itself a cocycle),
the class of `b_conn` is `tateδ hSA 0` of the class of `b''`.  This is
`deflLayerClass_eq_tateδ_of_deg` at `n = 0`, `m = 1`, with its four bridge hypotheses
discharged from the snake data. -/
-- blueprint.tex cup:tate (proof) — the degree-`0` instance of the descent core
private theorem deflLayerClass_one_eq_tateδ_zero {SA : ShortComplex (Rep ℤ H)}
    (hSA : SA.ShortExact) (b'' : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₃)
    (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex SA.X₃).d 0 (0 + 1)) b'' = 0)
    (b_lift : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₂)
    (b_conn : (completeStandardComplex ℤ H).X 1 ⟶ SA.X₁)
    (hbg : b_lift ≫ SA.g = b'')
    (hbf : b_conn ≫ SA.f = (completeStandardComplex ℤ H).d 1 0 ≫ b_lift)
    (hbconncocy : (completeStandardComplex ℤ H).d (1 + 1) 1 ≫ b_conn = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex SA.X₁).d 1 (1 + 1)) b_conn = 0) :
    deflLayerClass SA.X₁ 1 b_conn hcb
      = (TateCohomology.δ hSA 0).hom (deflLayerClass SA.X₃ 0 b'' hcb'') := by
  refine deflLayerClass_eq_tateδ_of_deg hSA 0 1 rfl
    ((homCochainComplex SA.X₃).cyclesMk b'' (0 + 1) (by simp) hcb'')
    (deflLayerClass SA.X₃ 0 b'' hcb'') b_lift b_conn ?_ ?_ ?_ ?_ hcb
  · -- hαclass: the comparison-bridge class of `deflLayerClass b''` is `homologyπ (cyclesMk b'')`
    exact ModuleCat.hom_inv_apply _ _
  · -- hlift: `b_lift ≫ g = iCycles (cyclesMk b'') = b''`
    rw [groupCohomology.homCochainComplexMap_f_hom_apply]
    have h := (homCochainComplex SA.X₃).i_cyclesMk (i := 0) b'' (0 + 1) (by simp) hcb''
    simp only [forget₂Ab_apply'] at h
    rw [h]
    exact hbg
  · -- hconn: `b_conn ≫ f = ∂ b_lift`
    rw [groupCohomology.homCochainComplexMap_f_hom_apply,
      show ((homCochainComplex SA.X₂).d 0 1).hom b_lift
          = (completeStandardComplex ℤ H).d 1 0 ≫ b_lift from by
        simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]; rfl]
    exact hbf
  · -- hcoc: `b_conn` is a cocycle (`.hom` form at `d 1 (0+2)`)
    rw [show ((homCochainComplex SA.X₁).d 1 (0 + 2)).hom b_conn
        = (completeStandardComplex ℤ H).d (1 + 1) 1 ≫ b_conn from by
      simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d]; rfl]
    exact hbconncocy

omit [DecidableEq H] in
/-- **Degree-`0` snake representative at a finite layer.**  For a short exact sequence `SA` of
`H`-modules (`H` finite) and a class `α ∈ Ĥ⁰(H, SA.X₃)`, there are a degree-`0` cocycle
`b'' : X_0 ⟶ SA.X₃` representing `α`, a lift `b_lift` of `b''` along `SA.g` (projectivity of
`X_0`) and a connecting cochain `b_conn` of `∂ b_lift` along `SA.f` (exactness + projectivity of
`X_1`), itself a cocycle, whose class is `tateδ hSA 0 α`.  This is the layer-independent core of
`exists_seamZeroRepr_layerDescent` and of its layer-parametrized variant
`exists_seamZeroRepr_layerDescent_at`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cohom:tate-les (seam) / cup:tate
theorem exists_deflLayerClass_snakeZero {SA : ShortComplex (Rep ℤ H)} (hSA : SA.ShortExact)
    (α : tateCohomology SA.X₃ 0) :
    ∃ (b'' : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₃)
      (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex SA.X₃).d 0 (0 + 1)) b'' = 0)
      (b_lift : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₂)
      (b_conn : (completeStandardComplex ℤ H).X 1 ⟶ SA.X₁)
      (hcb : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex SA.X₁).d 1 (1 + 1)) b_conn = 0),
      b_lift ≫ SA.g = b'' ∧
      b_conn ≫ SA.f = (completeStandardComplex ℤ H).d 1 0 ≫ b_lift ∧
      deflLayerClass SA.X₃ 0 b'' hcb'' = α ∧
      deflLayerClass SA.X₁ 1 b_conn hcb
          = (TateCohomology.δ hSA 0).hom (deflLayerClass SA.X₃ 0 b'' hcb'') := by
  -- Length (≈ 45 lines): necessary — it builds the four cochains of the statement (representing
  -- cycle, its lift, the connecting cochain) and their cocycle witnesses; the final identity is
  -- the extracted `deflLayerClass_one_eq_tateδ_zero`. No construction is at fault; not circular.
  have : Epi SA.g := hSA.epi_g
  have : Mono SA.f := hSA.mono_f
  -- Surjectivity of `homologyπ` extracts a representing cycle `za` for `α`.
  have hπ : Function.Surjective ((homCochainComplex SA.X₃).homologyπ 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨za, hza⟩ := hπ ((tateCohomologyIsoLinearYonedaHomology SA.X₃ 0).hom.hom α)
  -- `b''` is the underlying degree-`0` cochain of `za`, a cocycle.
  set b'' : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₃ :=
    ((homCochainComplex SA.X₃).iCycles 0).hom za with hb''def
  have hb''cocy : (completeStandardComplex ℤ H).d (0 + 1) 0 ≫ b'' = 0 := by
    have h := congr($((homCochainComplex SA.X₃).iCycles_d 0 (0 + 1)) za)
    simp only [groupCohomology.homCochainComplex, ChainComplex.linearYonedaObj_d,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  have hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
      ((homCochainComplex SA.X₃).d 0 (0 + 1)) b'' = 0 :=
    deflLayer_forget₂_cocycle SA.X₃ 0 b'' hb''cocy
  -- `cyclesMk b'' = za` (both have underlying cochain `b''`; `iCycles` is mono).
  have hzamk : (homCochainComplex SA.X₃).cyclesMk b'' (0 + 1) (by simp) hcb'' = za := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex SA.X₃).iCycles 0)).mp inferInstance
    have h := (homCochainComplex SA.X₃).i_cyclesMk (i := 0) b'' (0 + 1) (by simp) hcb''
    simpa only [forget₂Ab_apply', hb''def] using h
  -- `b_lift`: lift `b''` along the epi `SA.g` (projectivity of `X_0`).
  set b_lift : (completeStandardComplex ℤ H).X 0 ⟶ SA.X₂ := Projective.factorThru b'' SA.g
  have hbg : b_lift ≫ SA.g = b'' := Projective.factorThru_comp b'' SA.g
  -- `b_conn`: pull `∂ b_lift` back along the mono `SA.f` (exactness + projectivity of `X_1`).
  have hdblg : ((completeStandardComplex ℤ H).d 1 0 ≫ b_lift) ≫ SA.g = 0 := by
    rw [Category.assoc, hbg]
    -- `d 1 0 ≫ b'' = 0` is `d (0 + 1) 0 ≫ b'' = 0` (`1 ≡ 0 + 1` as numerals).
    exact hb''cocy
  set b_conn : (completeStandardComplex ℤ H).X 1 ⟶ SA.X₁ :=
    hSA.exact.liftFromProjective _ hdblg
  have hbf : b_conn ≫ SA.f = (completeStandardComplex ℤ H).d 1 0 ≫ b_lift :=
    hSA.exact.liftFromProjective_comp _ hdblg
  -- `b_conn` is a cocycle, via the mono `SA.f` and `∂∘∂ = 0`.
  have hbconncocy : (completeStandardComplex ℤ H).d (1 + 1) 1 ≫ b_conn = 0 := by
    rw [← cancel_mono SA.f, Category.assoc, hbf, ← Category.assoc,
      HomologicalComplex.d_comp_d, zero_comp, zero_comp]
  have hcb : (forget₂ (ModuleCat ℤ) Ab).map
      ((homCochainComplex SA.X₁).d 1 (1 + 1)) b_conn = 0 :=
    deflLayer_forget₂_cocycle SA.X₁ 1 _ hbconncocy
  -- The class identification `class(b'') = α`.
  have hd1 : deflLayerClass SA.X₃ 0 b'' hcb'' = α := by
    rw [deflLayerClass, hzamk, hza]
    exact ModuleCat.inv_hom_apply _ α
  exact ⟨b'', hcb'', b_lift, b_conn, hcb, hbg, hbf, hd1,
    deflLayerClass_one_eq_tateδ_zero hSA b'' hcb'' b_lift b_conn hbg hbf hbconncocy hcb⟩

end DegNormalForm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Degree-`0` seam representative + finite-layer descent (seam route-(1) core).**

For `T` short exact with trivializing `UT` and `α : tateProfinite T.X₃ 0`, there
is an open normal `W ≤ UT` and level-`W` `completeStandardComplex ℤ (G ⧸ W)`
cochain data `(b'', b_lift, b_conn)` — a degree-`0` seam cocycle `b''` for
`(tateProfiniteπ T.X₃ 0 le_rfl W).hom α`, a lift `b_lift` of `b''` along `g^W`,
and a connecting cochain `b_conn` for `∂ b_lift` along `f^W` — such that

* `deflLayerClass (Rep.quotientToInvariants T.X₃ W) 0 b'' = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α`,
* `deflLayerClass (Rep.quotientToInvariants T.X₁ W) 1 b_conn
      = (tateδ (layerShortExact T … W hWU) 0).hom (deflLayerClass … b'')`.

Seam analog of `Stage1Output` + `negConn_layer_eq_tateδ`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cohom:tate-les (seam) / cup:tate
theorem exists_seamZeroRepr_layerDescent
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (α : tateProfinite T.X₃ 0) :
    ∃ (W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (UT : Subgroup G))
      (b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G))
      (hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0
              (0 + 1)) b'' = 0)
      (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
      (hcb : (forget₂ (ModuleCat ℤ) Ab).map
          ((groupCohomology.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
              (1 + 1)) b_conn = 0),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift ∧
      deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
          = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α ∧
      deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
          = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) 0).hom
              (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'') := by
  -- The layer `W = UT` itself; the snake data is the layer-independent
  -- `exists_deflLayerClass_snakeZero` at that layer.
  exact ⟨UT, le_rfl, exists_deflLayerClass_snakeZero (layerShortExact T hT UT hT₁ hT₂ hT₃ UT le_rfl)
    ((tateProfiniteπ T.X₃ 0 le_rfl UT).hom α)⟩

end ContinuousCohomology
