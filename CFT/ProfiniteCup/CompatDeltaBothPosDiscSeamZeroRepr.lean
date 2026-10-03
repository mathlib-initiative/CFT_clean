/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage2NegFactor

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

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CFT.ProfiniteCup

open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

/-- Element-level unfolding of the `forget₂ (ModuleCat ℤ) Ab` functor on a morphism
(a local copy of the private helper in `CFT.Cup.HomComplexConnecting`). -/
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
private noncomputable local instance instFintypeOfFiniteCDBPSZR (α : Type*) [Finite α] :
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
    (n m : ℤ) (hm : n + 1 = m) (za : (CFT.Cup.homCochainComplex SA.X₃).cycles n)
    (α : tateCohomology SA.X₃ n)
    (a_lift : (CFT.Cup.homCochainComplex SA.X₂).X n)
    (a_conn : (CFT.Cup.homCochainComplex SA.X₁).X m)
    (hαclass : (CFT.Cup.tateCohomologyIsoLinearYonedaHomology SA.X₃ n).hom.hom α
        = ((CFT.Cup.homCochainComplex SA.X₃).homologyπ n).hom za)
    (hlift : ((CFT.Cup.homCochainComplexMap SA.g).f n).hom a_lift
        = ((CFT.Cup.homCochainComplex SA.X₃).iCycles n).hom za)
    (hconn : ((CFT.Cup.homCochainComplexMap SA.f).f m).hom a_conn
        = ((CFT.Cup.homCochainComplex SA.X₂).d n m).hom a_lift)
    (hcoc : ((CFT.Cup.homCochainComplex SA.X₁).d m (n + 2)).hom a_conn = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex SA.X₁).d m (m + 1)) a_conn = 0) :
    deflLayerClass SA.X₁ m a_conn hcb
      = hm ▸ (TateCohomology.δ hSA n).hom α := by
  subst hm
  exact deflLayerClass_eq_tateδ_of hSA n za α a_lift a_conn hαclass hlift hconn hcoc hcb

end DegNormalForm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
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
          ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0
              (0 + 1)) b'' = 0)
      (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
      (hcb : (forget₂ (ModuleCat ℤ) Ab).map
          ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
              (1 + 1)) b_conn = 0),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift ∧
      deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
          = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α ∧
      deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
          = (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU) 0).hom
              (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'') := by
  classical
  refine ⟨UT, le_rfl, ?_⟩
  set W : OpenNormalSubgroup G := UT with hWdef
  have hWU : (W : Subgroup G) ≤ (UT : Subgroup G) := le_rfl
  set hSA := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU with hSAdef
  have : Epi (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)) := hSA.epi_g
  have : Mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) := hSA.mono_f
  -- The finite-layer projection of `α`, and its bridge class in `homCochainComplex` homology.
  set αW : tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 :=
    (tateProfiniteπ T.X₃ 0 le_rfl W).hom α with hαWdef
  -- Surjectivity of `homologyπ` extracts a representing cycle `za` for `αW`.
  have hπ : Function.Surjective
      ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).homologyπ 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨za, hza⟩ := hπ
    ((tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        0).hom.hom αW)
  -- `b''` is the underlying degree-`0` cochain of `za`.
  set b'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
      ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G) :=
    ((homCochainComplex
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles 0).hom za with hb''def
  -- `b''` is a cocycle: `∂ ≫ b'' = 0`.
  have hb''cocy : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (0 + 1) 0 ≫ b'' = 0 := by
    have h := congr($((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles_d
      0 (0 + 1)) za)
    simp only [CFT.Cup.homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  have hcb'' : (forget₂ (ModuleCat ℤ) Ab).map
      ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).d 0 (0 + 1)) b'' = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hb''cocy
  -- `cyclesMk b'' = za` (both have underlying cochain `b''`; `iCycles` is mono).
  have hzamk : (CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
      b'' (0 + 1) (by simp) hcb'' = za := by
    apply (ModuleCat.mono_iff_injective
      ((homCochainComplex
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles 0)).mp inferInstance
    have h := (homCochainComplex
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).i_cyclesMk (i := 0)
      b'' (0 + 1) (by simp) hcb''
    simpa only [forget₂Ab_apply', hb''def] using h
  -- `b_lift`: lift `b''` along `g^W` using projectivity of `X_0` (`g^W` is epi).
  set b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 0
      ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G) :=
    Projective.factorThru b'' (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)) with hbliftdef
  have hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = b'' :=
    Projective.factorThru_comp b'' (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))
  -- `∂ b_lift` (degree `1`) and the fact that it dies under `g^W` (because `∂ b'' = 0`).
  set dbl : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
      ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G) :=
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift with hdbldef
  have hdblg : dbl ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G) = 0 := by
    rw [hdbldef, Category.assoc, hbg]
    -- `d 1 0 ≫ b'' = 0` is defeq to `d (0 + 1) 0 ≫ b'' = 0` (`1 ≡ 0 + 1`).
    exact hb''cocy
  -- `b_conn`: pull `∂ b_lift` back along the mono `f^W` using exactness + projectivity.
  set b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X 1
      ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G) :=
    hSA.exact.liftFromProjective dbl hdblg with hbconndef
  have hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
      = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift :=
    hSA.exact.liftFromProjective_comp dbl hdblg
  -- `b_conn` is a cocycle (`∂ ≫ b_conn = 0`), via the mono `f^W` and `∂∘∂ = 0`.
  have hbconncocy :
      (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 1) 1 ≫ b_conn = 0 := by
    have hchain : ((completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 1) 1
        ≫ b_conn) ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G) = 0 := by
      rw [Category.assoc, hbf, ← Category.assoc,
        HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).1 (hchain.trans zero_comp.symm)
  have hcb : (forget₂ (ModuleCat ℤ) Ab).map
      ((homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
          (1 + 1)) b_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 _ hbconncocy
  -- The layer-`W` `Ĥ⁰` class identification: `class(b'') = αW`.
  have hd1 : deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb''
      = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α := by
    change (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        0).inv.hom
        (((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).homologyπ 0).hom
          ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
            b'' (0 + 1) (by simp) hcb'')) = (tateProfiniteπ T.X₃ 0 le_rfl W).hom α
    rw [hzamk, hza]
    exact ModuleCat.inv_hom_apply _ αW
  -- The finite-layer descent, via the degree-normalized core at `n = 0`, `m = 1`.
  have hd2 : deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1 b_conn hcb
      = (TateCohomology.δ hSA 0).hom
          (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'') := by
    refine deflLayerClass_eq_tateδ_of_deg (H := G ⧸ (W : Subgroup G)) hSA 0 1 rfl
      ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk b'' (0 + 1)
          (by simp)
        hcb'')
      (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'')
      b_lift b_conn ?_ ?_ ?_ ?_ hcb
    · -- hαclass: the comparison-bridge class of `deflLayerClass b''` is `homologyπ (cyclesMk b'')`
      change (CFT.Cup.tateCohomologyIsoLinearYonedaHomology
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0).hom.hom
          (deflLayerClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) 0 b'' hcb'')
        = ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).homologyπ 0).hom
            ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
              b'' (0 + 1) (by simp) hcb'')
      exact ModuleCat.hom_inv_apply _ _
    · -- hlift: `b_lift ≫ g^W = iCycles (cyclesMk b'') = b''`
      change ((CFT.Cup.homCochainComplexMap (fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G))).f 0).hom
          b_lift
        = ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles 0).hom
            ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
              b'' (0 + 1) (by simp) hcb'')
      rw [CFT.Cup.homCochainComplexMap_f_hom_apply]
      rw [show ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).iCycles 0).hom
            ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
              b'' (0 + 1) (by simp) hcb'') = b'' from ?_]
      · exact hbg
      · have h := (homCochainComplex
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).i_cyclesMk (i := 0)
          b'' (0 + 1) (by simp) hcb''
        simpa only [forget₂Ab_apply'] using h
    · -- hconn: `b_conn ≫ f^W = ∂ b_lift`
      change ((CFT.Cup.homCochainComplexMap (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G))).f 1).hom
          b_conn
        = ((homCochainComplex (Rep.quotientToInvariants T.X₂ (W : Subgroup G))).d 0 1).hom b_lift
      rw [CFT.Cup.homCochainComplexMap_f_hom_apply,
        show ((homCochainComplex (Rep.quotientToInvariants T.X₂ (W : Subgroup G))).d 0 1).hom b_lift
            = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d 1 0 ≫ b_lift from by
          simp only [CFT.Cup.homCochainComplex, ChainComplex.linearYonedaObj_d]; rfl]
      exact hbf
    · -- hcoc: `b_conn` is a cocycle (`.hom` form at `d 1 (0+2)`)
      change ((homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
          (0 + 2)).hom b_conn = 0
      rw [show ((homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d 1
          (0 + 2)).hom b_conn
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (1 + 1) 1 ≫ b_conn from ?_]
      · exact hbconncocy
      · simp only [CFT.Cup.homCochainComplex, ChainComplex.linearYonedaObj_d]
        rfl
  exact ⟨b'', hcb'', b_lift, b_conn, hcb, hbg, hbf, hd1, hd2⟩

end CFT.ProfiniteCup
