/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2bFactor

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2Pass


/-!
# Route-(1) final assembly — stage 2d-i: positive factor in `a_conn`/`(m+1)` form

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body / `profinite-cup:cts-delta`.

Stage 2a (`CompatDeltaBothPosDiscStage2Pass.lean`) carries the **positive**
connecting factor as the layer class

    POS = deflLayerClass (Rep.quotientToInvariants S.X₁ W) (m + 1) a_conn hca

at the **integer** degree `m + 1`, of the cochain `a_conn`, whereas the delivered
stage-2b lemma `tateProfiniteι_deflLayerClass_eq_tateProfiniteδPosDisc`
(`CompatDeltaBothPosDiscStage2bFactor.lean`) is stated on the **descended**
cochain `descendContCochainMorphism S.X₁ W (m+1).toNat x` at the native degree
`((m+1).toNat : ℤ)`.

This module bridges the two spellings.  Stage 1 exposes the descend equality
`hCid : a_conn = eqToHom (…) ≫ descendContCochainMorphism S.X₁ W (m+1).toNat x …`,
and a small generic **`deflLayerClass` degree/`eqToHom`-transport helper**
(`deflLayerClass_eqToHom_transport`) shows that the degree-`eqToHom` on
`tateCohomology` moves the class of a degree-transported cochain to the class of
the original.  Composing gives the positive factor in the `a_conn`/`(m+1)` form
consumed by the stage-2 assembly (`…-4-2-4-3`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ContinuousCohomology groupCohomology

namespace ContinuousCohomology

/-! ## Generic degree/`eqToHom`-transport helper for `deflLayerClass` -/

section Transport

-- `Fintype` out of `[Finite]`: `port-source` carried a section-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CompatDeltaBothPosDiscStage2Pass.lean`).
noncomputable local instance instFintypeOfFiniteCDBPS2PC (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {H : Type} [Group H] [Finite H]

-- BUMP: A.1 `homCochainComplex` `linearYonedaObj` carrier seam (BUMP.md A.1 translation 5).
-- The statement itself reads `u : (homCochainComplex M).X a` as a morphism; the generated
-- `ChainComplex.linearYonedaObj_X` cannot fire (the carrier is only `u`'s binder type), and
-- `exact (Category.id_comp u).symm` fails under `with_implicit`: see the annotation.
set_option backward.isDefEq.respectTransparency.types false in
/-- Degree-reindexing `eqToHom` on the `Hom`-cochain object is precomposition by
the resolution's degree-`eqToHom`; local copy of the `private` helper in
`groupCohomology.TateConnectingCochain`. -/
private lemma homCochainComplex_X_eqToHom_apply' {M : Rep ℤ H} {a b : ℤ} (h : a = b)
    (u : (groupCohomology.homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (groupCohomology.homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex ℤ H).X n) h.symm) ≫ u := by
  subst h; simp

/-- **`deflLayerClass` degree/`eqToHom`-transport.**  If two cochains `u` (degree
`i`) and `v` (degree `j`) are related by the degree-`eqToHom` of the
`homCochainComplex` (`huv`), then, under the degree-`eqToHom` on `tateCohomology`,
the class of `u` at `i` maps to the class of `v` at `j`.  Both cocycle witnesses
`hu`, `hv` are proof-irrelevant. -/
-- blueprint.tex cup:delta-both-tate (a) — layer connecting homology class, degree recast
theorem deflLayerClass_eqToHom_transport (A : Rep ℤ H) {i j : ℤ} (h : i = j)
    (u : (groupCohomology.homCochainComplex A).X i) (v : (groupCohomology.homCochainComplex A).X j)
    (huv : (eqToHom (congrArg (fun n => (groupCohomology.homCochainComplex A).X n) h)).hom u = v)
    (hu : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex A).d i (i + 1)) u = 0)
    (hv : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex A).d j (j + 1)) v = 0) :
    (eqToHom (congrArg (tateCohomology A) h)).hom
        (deflLayerClass A i u hu)
      = deflLayerClass A j v hv := by
  subst h
  -- After `subst`, the two eqToHom bookkeeping morphisms are identities, and
  -- `u = v` by `huv`; the two cocycle proofs then agree by proof irrelevance.
  simp only [eqToHom_refl, ModuleCat.id_apply] at huv
  subst huv
  simp

end Transport

/-! ## Positive connecting factor in `a_conn`/`(m + 1)` form -/

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- BUMP: A.1 `homCochainComplex` `linearYonedaObj` carrier seam (BUMP.md A.1 translation 5).
-- `hca`/`hCid` pass Hom-typed cochains where carrier elements are expected; after `rw [hCid]`
-- the goal is not type-correct at `.implicit`, so the helper's `rw` needs the flag.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Stage 2d-i — positive connecting factor identification in `a_conn`/`(m+1)`
form.**  Restatement of the stage-2b crux
(`tateProfiniteι_deflLayerClass_eq_tateProfiniteδPosDisc`) on the layer class
`deflLayerClass (Rep.quotientToInvariants S.X₁ W) (m+1) a_conn hca_conn` at the **integer** degree
`m + 1` of the cochain `a_conn`, rather than on the descend/`toNat` cochain.

Consumes the stage-1 descend equality
`hCid : a_conn = eqToHom (…) ≫ descendContCochainMorphism S.X₁ W (m+1).toNat x …`,
transports the layer class through the degree-`eqToHom` on `tateCohomology`
(`deflLayerClass_eqToHom_transport`) to identify it with the stage-2b descend
class, then applies stage 2b.  Reduces `m` to a native `↑p` so that `↑p + 1` and
`↑((↑p+1).toNat)` are defeq. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem tateProfiniteι_deflLayerClass_a_conn_eq_tateProfiniteδPosDisc
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁)
    (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero (m + 1).toNat] (hpos : ¬ ((m + 1 : ℤ) ≤ 0))
    (W : OpenNormalSubgroup G)
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hconst : ∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ)
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          ((m + 1).toNat : ℤ) (((m + 1).toNat : ℤ) + 1))
        (descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix) = 0)
    (a_conn : (groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).X
        (m + 1))
    (hca_conn : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          (m + 1) (m + 1 + 1)) a_conn = 0)
    (hCid : a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
        ≫ descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (hahat : ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
        (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'')) :
    (tateProfiniteι S.X₁ (m + 1) hpos W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (m + 1).toNat).hom.hom
          ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
              (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)).hom
            (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn
                hca_conn)))
      = (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ m hm).hom ahat := by
  -- Transport the `a_conn`/`(m+1)` layer class to the descend/`toNat` layer class.
  have hdeg : (m + 1 : ℤ) = ((m + 1).toNat : ℤ) :=
    (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm
  have htrans :
      (eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
            hdeg)).hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1) a_conn hca_conn)
        = deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) ((m + 1).toNat : ℤ)
            (descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix) hca := by
    refine deflLayerClass_eqToHom_transport (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) hdeg
      a_conn (descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix) ?_ hca_conn hca
    -- The degree-`eqToHom` on the cochain object cancels the one recorded by `hCid`.
    rw [hCid, homCochainComplex_X_eqToHom_apply' hdeg]
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [htrans]
  -- Now the goal is exactly the stage-2b conclusion.
  exact tateProfiniteι_deflLayerClass_eq_tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ m hm hmn hpos
    W z'' hz'' z hlift x hconst hfix hx hxv hca ahat hahat

end ContinuousCohomology
