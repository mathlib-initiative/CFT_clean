/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeltaBothPosDiscStage1
import CFT.ProfiniteCohomology.InvariantsLeftExact
import CFT.Cup.TateConnectingCochain
import CFT.Cup.TateExplicit

/-!
# Route-(1) final assembly — stage 2a: cocycle-ness of the connecting cochains

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body (continuous-cochain
route, L6380–L6500) / `cup:delta-both-tate` (a).

This module is the first piece of **stage 2a**
(`dual-5-2-2-4-3-compat-lc-3-3-1-4-2-1`) of the route-(1) final assembly.  Stage
2a passes the level-`W` `DeflLayerBothChainIdentity` cochain identity (produced by
stage 1, `CompatDeltaBothPosDiscStage1.lean`) to layer-`W` `tateCohomology`
classes.  The *first* thing this needs is that the three connecting cochains

* `a_conn : (completeStandardComplex ℤ (G ⧸ W)).X (m + 1) ⟶ Rep.quotientToInvariants S.X₁ W`,
* `a''    : (completeStandardComplex ℤ (G ⧸ W)).X m       ⟶ Rep.quotientToInvariants S.X₃ W`,
* `b_conn : (completeStandardComplex ℤ (G ⧸ W)).X (negSucc N + 1)
    ⟶ Rep.quotientToInvariants T.X₁ W`,

are genuine **cocycles** of the `Hom_G(X_•, -)` cochain complex — equivalently
(`homCochainComplex_d_hom'`, `CFT/Cup/TateConnectingCochain.lean:288`) that the
next differential of the two-sided complete standard complex precomposes them to
`0`:

    (completeStandardComplex ℤ (G ⧸ W)).d (m + 2)      (m + 1)      ≫ a_conn = 0,
    (completeStandardComplex ℤ (G ⧸ W)).d (m + 1)       m          ≫ a''    = 0,
    (completeStandardComplex ℤ (G ⧸ W)).d (negSucc N+2)(negSucc N+1) ≫ b_conn = 0.

This is exactly what makes the four layer-`W` connecting homology classes
`POS = homologyπ a_conn`, `AHAT_W = homologyπ a''`, `NEGCONN = homologyπ b_conn`
of the stage-2a deliverable **well-typed**.

## Crux: no layer short-exact sequence for `S` is needed

The `a_conn`/`b_conn` cocycle facts use only that the fixed-point map
`fixedRepMap _ _ S.f W` (resp. `T.f`) is a **monomorphism** — i.e. the
left-exactness of `A ↦ A^W` (`fixedRepMap_mono`,
`CFT/ProfiniteCohomology/InvariantsLeftExact.lean:91`), which needs only `Mono
S.f` (from `hS.ShortExact`).  It does **not** need the forbidden layer short-exact
sequence for `S`.  The `a''` cocycle fact uses only `S.zero`
(`S.f ≫ S.g = 0`) and the functoriality of `fixedRepMap`.

These lemmas are stated in pure `completeStandardComplex`/`fixedRepMap` form (no
`homCochainComplex`, so no `Fintype (G ⧸ W)` diamond bookkeeping enters the
statements) and are consumed downstream to build the `cyclesMk` witnesses of the
stage-2a class identity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CFT.ProfiniteCup

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
private noncomputable local instance instFintypeOfFiniteCDBPS2P (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Cocycle-ness of the positive connecting cochain `a_conn`** (stage 2a).

From the connecting relation `a_conn ≫ f^W = ∂ ≫ a_lift` (the stage-1 `hfa`) and
the monomorphy of the fixed-point map `f^W := fixedRepMap S.X₁ S.X₂ S.f W`
(`fixedRepMap_mono`, needing only `Mono S.f` from `hS`), the next differential
precomposes `a_conn` to `0`, so `a_conn` is a `Hom_G(X_•, Rep.quotientToInvariants S.X₁ W)`
cocycle at degree `m + 1`.  No layer short-exact sequence for `S` is used. -/
-- blueprint.tex cup:delta-both-tate (a) — well-typedness of the positive connecting class
theorem deflLayer_a_conn_cocycle
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (W : OpenNormalSubgroup G) (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift) :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 2) (m + 1) ≫ a_conn = 0 := by
  have hmono : Mono (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) :=
    haveI := hS.mono_f; fixedRepMap_mono S.f (W : Subgroup G)
  rw [← cancel_mono (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)), Category.assoc, hfa,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, zero_comp]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Cocycle-ness of the deflated connecting cochain `a''`** (stage 2a).

`a'' = a_lift ≫ g^W` (the stage-1 `hga`), so its next differential is
`∂ ≫ a_lift ≫ g^W = (a_conn ≫ f^W) ≫ g^W` (by `hfa`), and
`f^W ≫ g^W = fixedRepMap (S.f ≫ S.g) W = fixedRepMap 0 W = 0` (`S.zero` +
functoriality of `fixedRepMap`).  Hence `a''` is a `Hom_G(X_•, Rep.quotientToInvariants S.X₃ W)`
cocycle at degree `m`.  This uses only `S.zero`, no mono/SES. -/
-- blueprint.tex cup:delta-both-tate (a) — well-typedness of the deflated positive class
theorem deflLayer_a''_cocycle
    (S : ShortComplex (Rep ℤ G)) (W : OpenNormalSubgroup G) (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift) :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a'' = 0 := by
  have hfg : fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = 0 := by
    rw [← fixedRepMap_comp, S.zero, fixedRepMap_zero]
  rw [← hga, ← Category.assoc, ← hfa, Category.assoc, hfg, comp_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Cocycle-ness of the negative connecting cochain `b_conn`** (stage 2a).

The `T`-side analogue of `deflLayer_a_conn_cocycle`: from the connecting relation
`b_conn ≫ f_T^W = ∂ ≫ b_lift` (the stage-1 negative-thread relation) and the
monomorphy of `f_T^W := fixedRepMap T.X₁ T.X₂ T.f W` (`fixedRepMap_mono`, needing
only `Mono T.f` from `hT`), the next differential precomposes `b_conn` to `0`, so
`b_conn` is a `Hom_G(X_•, Rep.quotientToInvariants T.X₁ W)` cocycle at degree `negSucc N + 1`. -/
-- blueprint.tex cup:delta-both-tate (a) — well-typedness of the negative connecting class
theorem deflLayer_b_conn_cocycle
    (T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (W : OpenNormalSubgroup G) (N : ℕ)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (hfb : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (Int.negSucc N + 1)
            (Int.negSucc N) ≫ b_lift) :
    (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (Int.negSucc N + 2)
        (Int.negSucc N + 1) ≫ b_conn = 0 := by
  have hmono : Mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)) :=
    haveI := hT.mono_f; fixedRepMap_mono T.f (W : Subgroup G)
  rw [← cancel_mono (fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)), Category.assoc, hfb,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, zero_comp]

/-! ## Class formation from a `completeStandardComplex`-cocycle cochain -/

section ClassBuilder

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- Applying `forget₂ (ModuleCat ℤ) Ab` to a `ModuleCat ℤ` morphism and evaluating
at an element is evaluating the underlying linear map (`forget₂_map` is `rfl`);
local copy of the `private` helper in `TateConnectingCochain`. -/
private lemma forget₂Ab_apply₂ {M N : ModuleCat ℤ} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat ℤ) Ab).map f x = f.hom x := rfl

omit [DecidableEq H] in
/-- The differential of `homCochainComplex` is precomposition with the resolution
differential: `∂ u = (X).d j i ≫ u`; local copy of the `private`
`homCochainComplex_d_hom'` in `TateConnectingCochain`. -/
private lemma homCochainComplex_d_hom₂ (A : Rep ℤ H) (i j : ℤ)
    (u : (CFT.Cup.homCochainComplex A).X i) :
    ((CFT.Cup.homCochainComplex A).d i j).hom u
      = (completeStandardComplex ℤ H).d j i ≫ u := by
  simp only [CFT.Cup.homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- **Layer homology class of a connecting cochain.** For a cochain
`u : X_i ⟶ A` (element of `homCochainComplex A` at degree `i`) that is a cocycle
(`hu`, in the `forget₂`-differential form required by `cyclesMk`), its Tate
cohomology class in `Ĥⁱ(H, A)` obtained by forming the `homCochainComplex`
homology class (`cyclesMk`/`homologyπ`) and transporting it back along the
comparison bridge `tateCohomologyIsoLinearYonedaHomology`.  This is the concrete
form of the layer-`W` connecting classes `POS`, `AHAT_W`, `NEGCONN`.

`@[implicit_reducible]`: a transparent wrapper — the named value of a composite of known maps
(`bridge.inv ∘ homologyπ ∘ cyclesMk`, no proof obligation beyond `cyclesMk`'s `next` index), so
consumers that compute with it see the composite without a transparency seam. -/
-- blueprint.tex cup:delta-both-tate (a) — layer connecting homology class
@[implicit_reducible]
noncomputable def deflLayerClass (A : Rep ℤ H) (i : ℤ)
    (u : (CFT.Cup.homCochainComplex A).X i)
    (hu : (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex A).d i (i + 1)) u = 0) :
    tateCohomology A i :=
  (CFT.Cup.tateCohomologyIsoLinearYonedaHomology A i).inv.hom
    (((CFT.Cup.homCochainComplex A).homologyπ i).hom
      ((CFT.Cup.homCochainComplex A).cyclesMk u (i + 1) (by simp) hu))

omit [DecidableEq H] in
/-- Convert a `completeStandardComplex`-cocycle relation `∂ ≫ u = 0` (the form of
the three cocycle lemmas above) into the `forget₂`-differential form of
`homCochainComplex` required by `cyclesMk`/`deflLayerClass`. -/
theorem deflLayer_forget₂_cocycle (A : Rep ℤ H) (i : ℤ)
    (u : (CFT.Cup.homCochainComplex A).X i)
    (hu : (completeStandardComplex ℤ H).d (i + 1) i ≫ u = 0) :
    (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex A).d i (i + 1)) u = 0 := by
  rw [forget₂Ab_apply₂, homCochainComplex_d_hom₂]; exact hu

end ClassBuilder

/-! ## Descent glue: passing a layer cochain identity to Tate classes

Local copies of the `private` comparison-bridge helpers of
`CFT.Cup.TateConnectingCochain` (`:480 ff`, not importable), plus the descent
computation of `tateCupOfDiagonal` on homology-class representatives.  These are
the ingredients of the abstract `tateCupOfDiagonal_delta_both` replay, specialised
to the layer group `H = G ⧸ W` and coefficient ring `ℤ`. -/

section DescentGlue

variable {H : Type} [Group H] [Finite H] [DecidableEq H]

/-- Degree-reindexing `eqToHom` on homology commutes with `homologyπ` (element
form); local copy of the `private` helper in `TateConnectingCochain`. -/
private lemma homologyπ_comp_eqToHom_apply'
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (eqToHom (congrArg (fun n => K.homology n) h)).hom ((K.homologyπ a).hom z)
      = (K.homologyπ b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z) := by
  subst h; simp

/-- Degree-reindexing `eqToHom` on cycles commutes with `iCycles` (element form);
local copy of the `private` helper in `TateConnectingCochain`. -/
private lemma iCycles_comp_eqToHom_apply'
    {K : CochainComplex (ModuleCat ℤ) ℤ} {a b : ℤ} (h : a = b) (z : K.cycles a) :
    (K.iCycles b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z)
      = (eqToHom (congrArg (fun n => K.X n) h)).hom ((K.iCycles a).hom z) := by
  subst h; simp

omit [DecidableEq H] in
-- BUMP: `(homCochainComplex M).X a ≡ ((completeStandardComplex ℤ H).X a ⟶ M)` is a
-- `linearYonedaObj` carrier seam, `default`-only (BUMP.md A.1 translation 5,
-- `linearYonedaObj` row).
set_option backward.isDefEq.respectTransparency.types false in
/-- Degree-reindexing `eqToHom` on the `Hom`-cochain object is precomposition by
the resolution's degree-`eqToHom`; local copy of the `private` helper. -/
private lemma homCochainComplex_X_eqToHom_apply' {M : Rep ℤ H} {a b : ℤ} (h : a = b)
    (u : (homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex ℤ H).X n) h.symm) ≫ u := by
  subst h; simp

omit [DecidableEq H] in
/-- The inverse comparison bridge commutes with the degree `eqToHom` bookkeeping
(element form); local copy of the `private` helper. -/
private lemma bridge_inv_eqToHom_apply' (S1 : Rep ℤ H) {a b : ℤ} (h : a = b)
    (x : (homCochainComplex S1).homology a) :
    (eqToHom (congrArg (tateCohomology S1) h)).hom
        ((tateCohomologyIsoLinearYonedaHomology S1 a).inv.hom x)
      = (tateCohomologyIsoLinearYonedaHomology S1 b).inv.hom
          ((eqToHom (congrArg (fun n => (homCochainComplex S1).homology n) h)).hom x) := by
  subst h; simp

omit [DecidableEq H] in
/-- `iCycles` of a cocycle cup is the chain-level cup on the underlying cochains;
local copy of the `private` helper. -/
private lemma iCycles_cyclesCup' {A B Cc : Rep ℤ H} (D : DiagonalApprox ℤ H)
    (φ : A ⊗ B ⟶ Cc) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex Cc).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[ℤ] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) :=
  iCycles_cyclesCup_cochainCup D φ p q za zb

omit [DecidableEq H] in
/-- `iCycles` (in `.hom` form) of a `cyclesMk` element recovers the underlying
cochain; local copy of the `private` helper. -/
private lemma iCycles_cyclesMk' {M : Rep ℤ H} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j)
    (x : (forget₂ (ModuleCat ℤ) Ab).obj ((homCochainComplex M).X i))
    (hx : ((forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex M).d i j)) x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x := by
  have h := (homCochainComplex M).i_cyclesMk x j hj hx
  simpa only [forget₂Ab_apply₂] using h

omit [DecidableEq H] in
-- Declared seam: unfolding `tateCupOfDiagonal` exposes `linearYonedaCupHomology` and
-- `cyclesCup` (both `api-lemma` verdicts; `dashboard/annotations.json`).
set_option backward.isDefEq.respectTransparency false in
/-- **Descent of `tateCupOfDiagonal` on chain-level homology classes.**  On the
tensor of two classes presented as `bridge.inv (homologyπ za)` and
`bridge.inv (homologyπ zb)` (the form of `deflLayerClass` and, via
`tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass`, of `tateNegClass`), the
Tate cup `tateCupOfDiagonal D` computes as `bridge.inv` of the homology class of
the chain-level cocycle cup `cyclesCup D φ p q (za ⊗ₜ zb)`.  Unfolds
`tateCupOfDiagonal`, cancels the three comparison bridges, and applies
`linearYonedaCupHomology_homologyπ_tmul`. -/
-- blueprint.tex cup:tate (proof: "class depends only on the classes of the factors")
theorem tateCupOfDiagonal_bridgeInv_homologyπ_tmul (D : DiagonalApprox ℤ H)
    {A B Cc : Rep ℤ H} (φ : A ⊗ B ⟶ Cc) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    (tateCupOfDiagonal D A B Cc φ p q).hom
        ((tateCohomologyIsoLinearYonedaHomology A p).inv.hom
            (((homCochainComplex A).homologyπ p).hom za) ⊗ₜ[ℤ]
          (tateCohomologyIsoLinearYonedaHomology B q).inv.hom
            (((homCochainComplex B).homologyπ q).hom zb))
      = (tateCohomologyIsoLinearYonedaHomology Cc (p + q)).inv.hom
          (((homCochainComplex Cc).homologyπ (p + q)).hom
            ((cyclesCup D φ p q).hom (za ⊗ₜ[ℤ] zb))) := by
  simp only [tateCupOfDiagonal, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_inv_apply]
  rw [linearYonedaCupHomology_homologyπ_tmul]

omit [DecidableEq H] in
-- `linearYonedaObj` carrier seam: the cochains are morphisms `X_n ⟶ A` fed to
-- `cyclesMk` on `(homCochainComplex A).X n` (BUMP.md A.1 translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **A two-term cochain identity lifts to cycles.**  If the chain-level identity
`a₁ ∪ b₃ + (-1)^p • a₃ ∪ b₁ = ∂ (a₂ ∪ b₂)` holds (degree bookkeeping by `eqToHom`), then
the cocycle cups of the four cocycles `a₁, b₃, a₃, b₁` (`cyclesCup` of their `cyclesMk`)
add up to the boundary `toCycles (a₂ ∪ b₂)` in the cycles of degree `p + q + 1`.  Both sides
are compared after `iCycles` (a monomorphism), where they are the two sides of the
hypothesis.  This is the cycle-level step of every two-term connecting-class identity. -/
-- blueprint.tex cup:delta-both-tate (a) — the coboundary dies on classes
private lemma cyclesCup_two_term_eq_toCycles (D : DiagonalApprox ℤ H)
    {A₁ A₂ A₃ B₁ B₂ B₃ Cc : Rep ℤ H}
    (ψr : A₁ ⊗ B₃ ⟶ Cc) (ψl : A₃ ⊗ B₁ ⟶ Cc) (ψ : A₂ ⊗ B₂ ⟶ Cc) (p q : ℤ)
    (a₁ : (completeStandardComplex ℤ H).X (p + 1) ⟶ A₁)
    (b₃ : (completeStandardComplex ℤ H).X q ⟶ B₃)
    (a₃ : (completeStandardComplex ℤ H).X p ⟶ A₃)
    (b₁ : (completeStandardComplex ℤ H).X (q + 1) ⟶ B₁)
    (a₂ : (completeStandardComplex ℤ H).X p ⟶ A₂)
    (b₂ : (completeStandardComplex ℤ H).X q ⟶ B₂)
    (ha₁ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex A₁).d (p + 1) (p + 1 + 1)) a₁ = 0)
    (hb₃ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex B₃).d q (q + 1)) b₃ = 0)
    (ha₃ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex A₃).d p (p + 1)) a₃ = 0)
    (hb₁ : (forget₂ (ModuleCat ℤ) Ab).map ((homCochainComplex B₁).d (q + 1) (q + 1 + 1)) b₁ = 0)
    (hchain : (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫
          cochainCup D ψr (p + 1) q a₁ b₃)
        + (Int.negOnePow p : ℤ) •
          (eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫
            cochainCup D ψl p (q + 1) a₃ b₁)
        = (completeStandardComplex ℤ H).d (p + q + 1) (p + q) ≫ cochainCup D ψ p q a₂ b₂) :
    (eqToHom (congrArg (fun n => (homCochainComplex Cc).cycles n)
          (show ((p + 1) + q : ℤ) = p + q + 1 by ring))).hom
        ((cyclesCup D ψr (p + 1) q).hom
          ((homCochainComplex A₁).cyclesMk a₁ (p + 1 + 1) (by simp) ha₁ ⊗ₜ[ℤ]
            (homCochainComplex B₃).cyclesMk b₃ (q + 1) (by simp) hb₃))
      + (-1 : ℤ) ^ p.natAbs •
          (eqToHom (congrArg (fun n => (homCochainComplex Cc).cycles n)
              (show (p + (q + 1) : ℤ) = p + q + 1 by ring))).hom
            ((cyclesCup D ψl p (q + 1)).hom
              ((homCochainComplex A₃).cyclesMk a₃ (p + 1) (by simp) ha₃ ⊗ₜ[ℤ]
                (homCochainComplex B₁).cyclesMk b₁ (q + 1 + 1) (by simp) hb₁))
      = ((homCochainComplex Cc).toCycles (p + q) (p + q + 1)).hom
          (cochainCup D ψ p q a₂ b₂) := by
  apply (ModuleCat.mono_iff_injective ((homCochainComplex Cc).iCycles (p + q + 1))).mp
    inferInstance
  rw [map_add, map_zsmul,
    iCycles_comp_eqToHom_apply' (show ((p + 1) + q : ℤ) = p + q + 1 by ring),
    iCycles_comp_eqToHom_apply' (show (p + (q + 1) : ℤ) = p + q + 1 by ring),
    iCycles_cyclesCup', iCycles_cyclesCup',
    iCycles_cyclesMk', iCycles_cyclesMk', iCycles_cyclesMk', iCycles_cyclesMk',
    homCochainComplex_X_eqToHom_apply' (show ((p + 1) + q : ℤ) = p + q + 1 by ring),
    homCochainComplex_X_eqToHom_apply' (show (p + (q + 1) : ℤ) = p + q + 1 by ring),
    ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, homCochainComplex_d_hom₂,
    ← Int.coe_negOnePow ℤ p]
  exact hchain

/-! ### Combinatorial residue helpers for the `⊥`-layer negative cochain

These are the pure-permutation-module value computations feeding
`botRelabelNegCochain_eq_componentNegEquiv_reduce` below. -/

open CFT.Foundations in
/-- Local re-derivation of the (private) `resDualDiagCongr_inv_eq`
(`CompatDeflLayerBothProfinite.lean`): the `.inv` of the negative-half relabel iso
expanded into its three composite factors. -/
private lemma resDualDiagCongr_inv_eq' {G₁ G₂ : Type} [Group G₁] [Group G₂]
    [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
    (e : G₁ ≃* G₂) (m : ℕ) :
    (resDualDiagCongr (k := ℤ) e m).inv
      = (dualStandardComplex_xIso ℤ G₁ m).hom ≫ (resDiagCongr e (m + 1)).inv
          ≫ (Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso ℤ G₂ m).inv := by
  refine Iso.inv_ext ?_
  rw [resDualDiagCongr_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

open CFT.Foundations in
/-- Local re-derivation of the (private) `resDualDiagCongr_inv_dsc_single`: on a
`dualStandardComplex_xIso` permutation generator, `(resDualDiagCongr e m).inv`
reindexes along `(relabelPi e (m+1)).symm`. -/
private lemma resDualDiagCongr_inv_dsx_single' {G₁ G₂ : Type} [Group G₁] [Group G₂]
    [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]
    (e : G₁ ≃* G₂) (m : ℕ) (c : Fin (m + 1) → G₁) :
    (resDualDiagCongr (k := ℤ) e m).inv
        ((dualStandardComplex_xIso ℤ G₁ m).inv (MonoidAlgebra.single c (1 : ℤ)))
      = (dualStandardComplex_xIso ℤ G₂ m).inv
          (MonoidAlgebra.single ((relabelPi e (m + 1)).symm c) (1 : ℤ)) := by
  rw [resDualDiagCongr_inv_eq']
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rw [resDiagCongr_inv_single]
  rfl

open CFT.Foundations in
/-- Value of `(dualStandardComplexValueEquiv B n).symm w` on a native
`dualStandardComplex_xIso` permutation generator: it reads off `w` at that index.
The two `dualStandardComplex_xIso` factors cancel; the residue is
`Rep.ofMulActionValueEquiv_symm_hom_single`. -/
private lemma dualValueEquiv_symm_dsx_inv_single {G : Type} [Group G] [Finite G] [DecidableEq G]
    (B : Rep ℤ G) (n : ℕ) (w : Rep.EquivariantValueFun B (Fin (n + 1) → G))
    (tbar : Fin (n + 1) → G) :
    ((dualStandardComplexValueEquiv B n).symm w)
        ((dualStandardComplex_xIso ℤ G n).inv (MonoidAlgebra.single tbar (1 : ℤ)))
      = (w : (Fin (n + 1) → G) → B) tbar := by
  have hf : (dualStandardComplexValueEquiv B n).symm w
      = (dualStandardComplex_xIso ℤ G n).hom
          ≫ (Rep.ofMulActionValueEquiv B (Fin (n + 1) → G)).symm w := by
    rw [dualStandardComplexValueEquiv, LinearEquiv.symm_trans_apply, Linear.homCongr_symm_apply]
    simp only [Iso.refl_inv, Category.comp_id]
  rw [hf, ConcreteCategory.comp_apply,
    show (ConcreteCategory.hom (dualStandardComplex_xIso ℤ G n).hom)
        ((ConcreteCategory.hom (dualStandardComplex_xIso ℤ G n).inv)
          (MonoidAlgebra.single tbar (1 : ℤ)))
      = MonoidAlgebra.single tbar (1 : ℤ) from by
      rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]]
  exact Rep.ofMulActionValueEquiv_symm_hom_single B (Fin (n + 1) → G) w tbar

-- Declared seam: `botLayerSourceCoeffIso` is read as the identity on carriers (`hcoe`); its
-- `_hom_apply` API is private to `CompatDeflLayerBothProfinite` (`dashboard/annotations.json`).
-- (The `.types` variant: the full flag breaks the `resDualDiagCongr_inv_dsx_single'` rewrite.)
set_option backward.isDefEq.respectTransparency.types false in
open CFT.Foundations CFT.ProfiniteCohomology CFT.ProfiniteCup in
/-- **Native-basis value of the reconciled `⊥`-layer negative cochain.**  On the
permutation generator `dualStandardComplex_xIso.inv (single u 1)`, the cochain
`botRelabelNegCochain A N y` evaluates to `y u`: the relabel component carries the
generator to the collapsed model `H ⧸ ⊥`, the deflation transversal fibre above
`mk' ⊥ ∘ u` is the singleton `{u}`, and the source-coefficient iso `A^⊥ ≅ A`
is the identity on carriers. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
private lemma botRelabelNegCochain_dsx_inv_single (A : Rep ℤ H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H)) (u : Fin (N + 1) → H) :
    (Rep.Hom.hom (botRelabelNegCochain A N y))
        ((Rep.Hom.hom (dualStandardComplex_xIso ℤ H N).inv) (MonoidAlgebra.single u (1 : ℤ)))
      = (y : (Fin (N + 1) → H) → A) u := by
  classical
  -- Peel the three composites of `botRelabelNegCochain` through its equation lemma.
  rw [botRelabelNegCochain, Rep.hom_comp, Rep.hom_comp]
  simp only [Representation.IntertwiningMap.comp_apply,
    completeStandardComplexRelabelIso_hom_f_negSucc]
  rw [resDualDiagCongr_inv_dsx_single', Rep.resMap_hom_apply, deflNegCochain,
    dualValueEquiv_symm_dsx_inv_single]
  set tbar : Fin (N + 1) → H ⧸ (⊥ : Subgroup H) :=
    (relabelPi (botQuotientEquiv (H := H)).symm (N + 1)).symm u with htbar
  -- `botLayerSourceCoeffIso` is the identity on carriers; expose the fibre sum.
  have hcoe : (botLayerSourceCoeffIso A).hom
        ((deflFiberSumFun A (⊥ : Subgroup H) N y :
            (Fin (N + 1) → H ⧸ (⊥ : Subgroup H)) →
              Rep.quotientToInvariants A (⊥ : Subgroup H)) tbar)
      = (((deflFiberSumFun A (⊥ : Subgroup H) N y :
            (Fin (N + 1) → H ⧸ (⊥ : Subgroup H)) →
              Rep.quotientToInvariants A (⊥ : Subgroup H)) tbar :
            Rep.quotientToInvariants A (⊥ : Subgroup H)) : A) := rfl
  rw [hcoe, deflFiberSumFun_apply]
  -- The ⊥-transversal fibre above `tbar` is the singleton `{u}`.
  have hu : (fun i => QuotientGroup.mk' (⊥ : Subgroup H) (u i)) = tbar := by
    funext i; rw [htbar, relabelPi_symm_apply]; rfl
  have hinj : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' (⊥ : Subgroup H))
  have : Subsingleton {τ : Fin (N + 1) → H //
      (fun i => QuotientGroup.mk' (⊥ : Subgroup H) (τ i)) = tbar} :=
    ⟨by
      rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
      apply Subtype.ext
      funext i
      exact hinj (by rw [congrFun hσ i, congrFun hτ i])⟩
  rw [Fintype.sum_subsingleton _ (⟨u, hu⟩ : {τ : Fin (N + 1) → H //
    (fun i => QuotientGroup.mk' (⊥ : Subgroup H) (τ i)) = tbar})]

-- BUMP: A.1 `linearYonedaObj` carrier seam (see `homCochainComplex_X_eqToHom_apply'`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Underlying-cochain reconciliation of the `⊥`-layer negative cochain.**  As
morphisms `(completeStandardComplex ℤ H).X (Int.negSucc N) ⟶ A` (equivalently
elements of `(homCochainComplex A).X (Int.negSucc N)`), the reconciled `⊥`-layer
cochain `botRelabelNegCochain A N y` coincides on the nose with the canonical
source-column representative `componentNegEquiv A N (reduce A N y)` — the
underlying cochain of `tateNegClassHomCochainCycle A N y hy`
(`iCycles_tateNegClassHomCochainCycle`).

This is the pure combinatorial residue of the class-level reconciliation
`homologyπ_cyclesMk_botRelabelNegCochain`: once the comparison bridge, the
`homologyπ`/`cyclesMk` layer, and the `iCycles`-mono reduction have been peeled
off (all machine-checked below), the two cocycles are identical iff their
underlying negative-degree cochains are.  At the trivial subgroup `⊥` the
deflation transversal fibre sum `deflFiberSumFun A ⊥ N y` collapses to `y`
(each fibre of `H → H ⧸ ⊥` is a singleton), and the relabel/source-coefficient
transports (`botRelabelNegCochain`) cancel against the `H ⧸ ⊥ ≅ H`,
`A^⊥ ≅ A` identifications, leaving exactly `componentNegEquiv A N (reduce A N y)`. -/
theorem botRelabelNegCochain_eq_componentNegEquiv_reduce (A : Rep ℤ H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H)) :
    (botRelabelNegCochain A N y : (homCochainComplex A).X (Int.negSucc N))
      = tateComplexIsoLinearYoneda.componentNegEquiv A N (CFT.Foundations.reduce A N y) := by
  -- Length (≈ 45 tactic lines): necessary — after the value-function injectivity reduction the
  -- residue is the equivariance computation `u = u 0 • partialProd (…)` (`key`, `hsmul`, `hy`),
  -- which no imported lemma states for `EquivariantValueFun`; the two native-basis value
  -- lemmas it splices are already extracted above (`botRelabelNegCochain_dsx_inv_single`,
  -- `componentNegEquiv_reduce_dsx_inv_single`). Not circular; strategy is direct.
  -- (No `classical`: the ambient section `[DecidableEq H]` is the *only* decidability
  -- instance in play, avoiding a `Classical.propDecidable`-vs-`[DecidableEq H]` diamond
  -- in the permutation-module isos, which desynchronises across import contexts.)
  -- Both sides are morphisms `(dualStandardComplex ℤ H).X N ⟶ A` (= `X (negSucc N) ⟶ A`);
  -- compare them through the injective value-function equivalence.  Fixing the domain
  -- object to `dualStandardComplex.X N` (via a single `show`) keeps the later steps off
  -- the (heavy) `X (negSucc N) ≡ dualStandardComplex.X N` whnf so the module builds fast.
  show (botRelabelNegCochain A N y : (dualStandardComplex ℤ H).X N ⟶ A)
      = tateComplexIsoLinearYoneda.componentNegEquiv A N (CFT.Foundations.reduce A N y)
  -- The value function of a negative cochain reads it on the native permutation basis.
  -- Stated in `Rep.Hom.hom` form so the `componentNegEquiv` value lemma matches
  -- *syntactically* below — crucial, since `⇑(componentNegEquiv …)` whnf-diverges.
  have hval : ∀ (F : (dualStandardComplex ℤ H).X N ⟶ A) (u : Fin (N + 1) → H),
      (dualStandardComplexValueEquiv A N F : (Fin (N + 1) → H) → A) u
        = (Rep.Hom.hom F) ((Rep.Hom.hom (dualStandardComplex_xIso ℤ H N).inv)
            (MonoidAlgebra.single u (1 : ℤ))) := by
    intro F u
    change (Linear.homCongr ℤ (dualStandardComplex_xIso ℤ H N) (Iso.refl A) F).hom
        (MonoidAlgebra.single u (1 : ℤ)) = _
    rw [Linear.homCongr_apply]
    simp only [Iso.refl_hom, Category.comp_id]
    rfl
  apply (dualStandardComplexValueEquiv A N).injective
  apply Subtype.ext
  funext u
  change (dualStandardComplexValueEquiv A N (botRelabelNegCochain A N y)
        : (Fin (N + 1) → H) → A) u
      = (dualStandardComplexValueEquiv A N
          (tateComplexIsoLinearYoneda.componentNegEquiv A N (CFT.Foundations.reduce A N y))
        : (Fin (N + 1) → H) → A) u
  rw [hval, hval]
  -- Residue: the equivariance of `y`, since `u = (u 0) • partialProd(…)`.
  have key : ∀ j : Fin (N + 1),
      Fin.partialProd (fun i : Fin N => (u i.castSucc)⁻¹ * u i.succ) j = (u 0)⁻¹ * u j := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialProd_succ, ih]; group
  have hsmul : ((u 0) • Fin.partialProd (fun i : Fin N => (u i.castSucc)⁻¹ * u i.succ)
        : Fin (N + 1) → H) = u := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, key j]
    group
  have hy : (y : (Fin (N + 1) → H) → A) u
      = A.ρ (u 0) ((y : (Fin (N + 1) → H) → A)
          (Fin.partialProd (fun i : Fin N => (u i.castSucc)⁻¹ * u i.succ))) := by
    conv_lhs => rw [← hsmul]
    exact y.2 (u 0) (Fin.partialProd (fun i : Fin N => (u i.castSucc)⁻¹ * u i.succ))
  -- Splice in the two native-basis value lemmas.  The `botRelabelNegCochain` lemma carries
  -- the section `[DecidableEq H]`; the `componentNegEquiv` lemma carries `Classical.decEq H`
  -- (baked into `componentNegEquiv`/`reduce`).  All residual differences are therefore
  -- `Subsingleton (DecidableEq H)` instance arguments; `convert … using 1000` closes each
  -- of them itself (robust to instance drift across contexts, unlike `rw`).
  refine Eq.trans ?_ (Eq.trans hy ?_)
  · convert botRelabelNegCochain_dsx_inv_single A N y u using 1000
  · convert (tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single
        A N y u).symm using 1000

-- BUMP: A.1 `linearYonedaObj` carrier seam (`iCycles_cyclesMk` on `homCochainComplex`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The reconciled `⊥`-layer negative cochain `botRelabelNegCochain A N y`
represents the negative Tate class `tateNegClass A N y hy`.**  Its class in
`Ĥ⁻ᴺ⁻¹(H, A)` (obtained by forming the `homCochainComplex` homology class of the
cocycle and transporting along the comparison bridge) is exactly
`tateNegClass A N y hy`.  This is the class-level correctness statement of the
bot-relabel construction; the proof reconciles the two chain representatives
(`botRelabelNegCochain` vs. the canonical `tateNegClassHomCochainCycle`, whose
class is `tateNegClass` via `tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass`),
which are cohomologous. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / cup:tate (Prop. 2.13)
theorem homologyπ_cyclesMk_botRelabelNegCochain (A : Rep ℤ H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H))
    (hy : CFT.Foundations.IsCompleteResolutionCocycle A N y) :
    ((homCochainComplex A).homologyπ (Int.negSucc N)).hom
        ((homCochainComplex A).cyclesMk (botRelabelNegCochain A N y)
          (Int.negSucc N + 1) (by simp)
          (deflLayer_forget₂_cocycle A (Int.negSucc N) (botRelabelNegCochain A N y)
            (botRelabelNegCochain_comp_d A N y hy)))
      = (tateCohomologyIsoLinearYonedaHomology A (Int.negSucc N)).hom.hom
          (CFT.Cup.tateNegClass A N y hy) := by
  -- Reduce the class identity to equality of the two cocycles, then (via the
  -- `iCycles`-mono of `homCochainComplex`) to equality of their underlying
  -- negative-degree cochains, which is `botRelabelNegCochain_eq_componentNegEquiv_reduce`.
  have hcyc :
      (homCochainComplex A).cyclesMk (botRelabelNegCochain A N y)
          (Int.negSucc N + 1) (by simp)
          (deflLayer_forget₂_cocycle A (Int.negSucc N) (botRelabelNegCochain A N y)
            (botRelabelNegCochain_comp_d A N y hy))
        = tateNegClassHomCochainCycle A N y hy := by
    apply (ModuleCat.mono_iff_injective
      ((homCochainComplex A).iCycles (Int.negSucc N))).mp inferInstance
    rw [iCycles_cyclesMk', iCycles_tateNegClassHomCochainCycle A N y hy]
    exact botRelabelNegCochain_eq_componentNegEquiv_reduce A N y
  rw [hcyc]
  simp only [CFT.Cup.tateNegClass]
  rw [tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass A N y hy]

end DescentGlue

/-! ## Stage-2a output package and existence theorem -/

open scoped Classical in
/-- **Stage-2a output package** at a fixed open normal `W`.  Extends the stage-1
data with the derived cocycle witnesses for the three connecting cochains and the
**level-`W` two-term `tateCupOfDiagonal … = 0` class identity** obtained by
passing `DeflLayerBothChainIdentity` to layer-`W` `tateCohomology` classes.  The
four connecting homology classes are

* `POS      = deflLayerClass (Rep.quotientToInvariants S.X₁ W) (m+1) a_conn`,
* `AHAT_W   = deflLayerClass (Rep.quotientToInvariants S.X₃ W) m a''`,
* `NEGCONN  = deflLayerClass (Rep.quotientToInvariants T.X₁ W) (negSucc N + 1) b_conn`,
* `NEGα     = tateNegClass (Rep.quotientToInvariants T.X₃ W) N y hy`,

spelled out in the identity so stage 2b/2c can identify them with the
whole-module connecting classes.  `W` is explicit to keep the identity out from
under an existential during statement elaboration (mirrors `Stage1Output`).

`@[implicit_reducible]`: a transparent wrapper — a named `Prop` (an `∃ … ∧ …` with no data of
its own, like `Stage1Output`), so the producer's anonymous-constructor proof and the consumers'
`obtain` see through it without a transparency seam. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body / cup:delta-both-tate (a)
@[implicit_reducible]
def Stage2aOutput
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hd₃ : ProfiniteCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N))
    (W : OpenNormalSubgroup G) : Prop :=
  -- `φ` is part of the uniform stage-1/2 interface but not of this identity; the `let`
  -- (zeta-reducible) is the use that keeps the binder name of `port-source` (TechDebt §12).
  let _ := φ
  ∃ (D : CFT.Cup.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (_hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift)
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : CFT.Foundations.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    -- the positive **continuous** datum threaded from stage 1 (exposes the descend
    -- identities so stage 2b can rewrite `a_conn` to the descend of `x`).
    (z : contCochainSubmodule S.X₂ m.toNat)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hcz : (∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcx : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ)
    (_hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (_hx : ∀ g, S.f.hom (x.val g) =
        (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (_hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0)
    (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
    (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
        ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G))
    (_hbg : b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
        = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (hbf : b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift)
    -- derived cocycle witnesses (the three cocycle lemmas of this module,
    -- in the `forget₂`-differential form required by `cyclesMk`)
    (hca : (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          (m + 1) (m + 1 + 1))
        a_conn = 0)
    (haa : (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d m (m + 1))
        a'' = 0)
    (hcb : (forget₂ (ModuleCat ℤ) Ab).map
        ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
          (Int.negSucc N + 1) (Int.negSucc N + 1 + 1)) b_conn = 0),
    ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
              (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'') ∧
    (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α
        = CFT.Cup.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy ∧
    a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)
        ≫ descendContCochainMorphism S.X₂ W m.toNat z hcz.1 hcz.2 ∧
    a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
        ≫ descendContCochainMorphism S.X₁ W (m + 1).toNat x hcx.1 hcx.2 ∧
    -- the level-`W` two-term `tateCupOfDiagonal … = 0` class identity
    (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
          (show ((m + 1) + Int.negSucc N : ℤ) = m + Int.negSucc N + 1 by ring))).hom
        ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
            (Rep.quotientToInvariants C (W : Subgroup G))
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G)) (m + 1)
            (Int.negSucc N)).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca ⊗ₜ[ℤ]
            CFT.Cup.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy))
      + ((-1 : ℤ) ^ m.natAbs) •
          (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (m + (Int.negSucc N + 1) : ℤ) = m + Int.negSucc N + 1 by ring))).hom
            ((CFT.Cup.tateCupOfDiagonal D (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G)) m
                (Int.negSucc N + 1)).hom
              (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa ⊗ₜ[ℤ]
                deflLayerClass (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Int.negSucc N + 1)
                  b_conn hcb))
      = 0

open scoped Classical in
-- BUMP: A.1 `linearYonedaObj` carrier seam (`iCycles_cyclesMk`, `ConcreteCategory.comp_apply`
-- on `homCochainComplex`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Route-(1) final assembly, stage 2a.**  Passing the stage-1 level-`W`
`DeflLayerBothChainIdentity` cochain identity to layer-`W` `tateCohomology`
classes yields, for the same open normal `W`, the `Stage2aOutput` package: the RHS
coboundary vanishes on classes, and each surviving `cochainCup` class is
re-expressed as `tateCupOfDiagonal` of the connecting-datum homology classes,
producing the two-term class identity `= 0`.  Consumes
`profiniteCup_delta_both_posDisc_neg_stage1`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) proof body (continuous-cochain route, L6380–L6500)
-- blueprint.tex profinite-cup:cts-delta / cup:delta-both-tate (a)
theorem profiniteCup_delta_both_posDisc_neg_stage2a
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (hd₁ : ProfiniteCohomology.IsDiscrete S.X₁) (hd₂ : ProfiniteCohomology.IsDiscrete S.X₂)
    (hd₃ : ProfiniteCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N)) :
    ∃ (W : OpenNormalSubgroup G) (_hWU : (W : Subgroup G) ≤ (UT : Subgroup G)),
      Stage2aOutput S T C φ φ_left φ_right hd₃ m hm hmn N hi ahat α W := by
  -- Length (≈ 75 lines): mostly the bookkeeping of the three cocycle witnesses and the bridge /
  -- `eqToHom` rewrites at concrete `Rep.quotientToInvariants _ W` coefficients, whose spelled-out
  -- types make each step several lines. The one reusable mathematical step — a two-term cochain
  -- identity lifts to cycles — is extracted as `cyclesCup_two_term_eq_toCycles` (it was a 45-line
  -- inline `have`). No construction is at fault (stage 1 hands over exactly the needed data);
  -- not circular: the extracted lemma is generic in the coefficients and uses no stage-2 fact.
  obtain ⟨W, hWU, hout⟩ := profiniteCup_delta_both_posDisc_neg_stage1 S T hS hT C φ φ_left φ_right
    hleft hright hd₁ hd₂ hd₃ UT hT₁ hT₂ hT₃ m hm hmn N hi ahat α
  obtain ⟨D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy,
    z, x, hcz, hcx, hlift, hx, hxv, hahat, hyclass, hLid, hCid, hE⟩ := hout
  obtain ⟨b_lift, b_conn, hbg, hbf, hchainid⟩ := hE
  -- derived cocycle witnesses via the three cocycle lemmas of this module.
  have hca : (forget₂ (ModuleCat ℤ) Ab).map
      ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
        (m + 1) (m + 1 + 1))
      a_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn (by
      have h := deflLayer_a_conn_cocycle S hS W m a_lift a_conn hfa
      rwa [show (m + 1 + 1 : ℤ) = m + 2 by ring])
  have haa : (forget₂ (ModuleCat ℤ) Ab).map
      ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d m (m + 1))
      a'' = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a''
      (deflLayer_a''_cocycle S W m a_lift a_conn a'' hga hfa)
  have hcb : (forget₂ (ModuleCat ℤ) Ab).map
      ((CFT.Cup.homCochainComplex (Rep.quotientToInvariants T.X₁ (W : Subgroup G))).d
        (Int.negSucc N + 1) (Int.negSucc N + 1 + 1)) b_conn = 0 :=
    deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Int.negSucc N + 1)
      b_conn (by
        have h := deflLayer_b_conn_cocycle T hT W N b_lift b_conn hbf
        rwa [show (Int.negSucc N + 1 + 1 : ℤ) = Int.negSucc N + 2 by ring])
  have hnb := deflLayer_forget₂_cocycle (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (Int.negSucc N) (botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (botRelabelNegCochain_comp_d (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy)
  refine ⟨W, hWU, D, z'', hz'', a_lift, a_conn, a'', hga, hfa, y, hy,
    z, x, hcz, hcx, hlift, hx, hxv, b_lift, b_conn, hbg, hbf,
    hca, haa, hcb, hahat, hyclass, hLid, hCid, ?_⟩
  -- The two-term `tateCupOfDiagonal … = 0` class identity: replay the abstract
  -- descent `tateCupOfDiagonal_delta_both` at the stage-1 cochains
  -- (`DeflLayerBothChainIdentity`), killing the RHS coboundary on classes and
  -- re-expressing each surviving `cochainCup` class via
  -- `linearYonedaCupHomology_homologyπ_tmul` + the `iCycles_cyclesCup'` bridge.
  simp only [deflLayerClass]
  -- rewrite the negative Tate class factor as a bridge-inverse homology class of
  -- the bot-relabel negative cochain (whose class is `tateNegClass`).
  rw [show CFT.Cup.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy
        = (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (Int.negSucc N)).inv.hom
            (((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).homologyπ
                (Int.negSucc N)).hom
              ((homCochainComplex (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).cyclesMk
                (botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
                (Int.negSucc N + 1) (by simp)
                hnb)) from by
      rw [homologyπ_cyclesMk_botRelabelNegCochain
          (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y hy,
        ModuleCat.inv_hom_apply]]
  rw [tateCupOfDiagonal_bridgeInv_homologyπ_tmul, tateCupOfDiagonal_bridgeInv_homologyπ_tmul,
    bridge_inv_eqToHom_apply' (Rep.quotientToInvariants C (W : Subgroup G))
      (show ((m + 1) + Int.negSucc N : ℤ) = m + Int.negSucc N + 1 by ring),
    bridge_inv_eqToHom_apply' (Rep.quotientToInvariants C (W : Subgroup G))
      (show (m + (Int.negSucc N + 1) : ℤ) = m + Int.negSucc N + 1 by ring)]
  have hinj : Function.Injective (ModuleCat.Hom.hom
      (tateCohomologyIsoLinearYonedaHomology (Rep.quotientToInvariants C (W : Subgroup G))
        (m + Int.negSucc N + 1)).inv) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← map_zsmul, ← map_add,
    ← map_zero (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology
      (Rep.quotientToInvariants C (W : Subgroup G)) (m + Int.negSucc N + 1)).inv), hinj.eq_iff,
    homologyπ_comp_eqToHom_apply'
      (show ((m + 1) + Int.negSucc N : ℤ) = m + Int.negSucc N + 1 by ring),
    homologyπ_comp_eqToHom_apply'
      (show (m + (Int.negSucc N + 1) : ℤ) = m + Int.negSucc N + 1 by ring),
    ← map_zsmul, ← map_add]
  -- the argument is the coboundary `∂ (cochainCup φ a_lift b_lift)`, killed by
  -- `homologyπ` (`toCycles_comp_homologyπ`); the boundary identity is exactly the
  -- stage-1 `hchainid` after reconciling the sign `(-1)^m.natAbs = m.negOnePow`.
  have hbd := cyclesCup_two_term_eq_toCycles D
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G)) m (Int.negSucc N)
    a_conn (botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    a'' b_conn a_lift b_lift hca hnb haa hcb hchainid
  rw [hbd, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  simp

end CFT.ProfiniteCup
