/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamNorm

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfinite


/-!
# Degree-`(-1)` norm-kernel negative cochain over the complete standard complex

Task `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1-1` (blueprint
`prop:profinite-cup-compat` (v'-β), continuous-cochain route (1)).

This module builds the **degree-`-1` / norm-kernel analog of `deflNegCochain`**
(`CFT/ProfiniteCup/CompatLeibnizCore.lean`).  At Tate degree `-1`
(`Int.negSucc 0`, i.e. `N = 0`) the value-function complete-resolution model
`deflNegCochain` / `groupCohomology.tateNegClass` is invalid — it carries `[NeZero N]`
and `IsCompleteResolutionCocycle A 0` is vacuously true (see
`CFT/Foundations/TateNegModel.lean`).  Instead the negative factor at degree
`-1` is represented by a **norm-kernel element** `a ∈ ₙA = ker N_G` (encoded via
`normCoinvariantsToInvariants`, exactly as `groupCohomology.tateNegOneClass`), and the
corresponding negative-degree cochain over `completeStandardComplex k H` at
`Int.negSucc 0` is built directly from `a` as the equivariant value function
`τ ↦ A.ρ (τ 0) a`.

The cocycle obligation for this cochain is the **seam** differential
`(completeStandardComplex).d (Int.negSucc 0 + 1) (Int.negSucc 0) = ∂₀ = ε ≫ μ`
(the norm seam, `CompleteStandardComplex.d_zero_negOne`).  Unlike the
strictly-negative-degree deflation cochain (where the incoming differential is an
interior dual differential), here the incoming differential *is* the `H`-norm on
the permutation module `k[H^1]` (`completeSeam_comp_dualXIso_eq_norm`), so the
cocycle condition is exactly the norm-kernel hypothesis `∑_σ A.ρ σ a = 0`
after a right-translation reindexing.

## Interface note

Following the established `deflNegCochain` pattern (which takes only the value
function `x`, with the cocycle hypothesis `hx` deferred to
`deflNegCochain_comp_d`), `nkNegOneCochain A a` takes only the element `a`; the
norm-kernel hypothesis `ha` is consumed by the cocycle lemma
`nkNegOneCochain_comp_d A a ha`.

## Reuse

* `TateCohomology.dualStandardComplexValueEquiv` (value-function description of a
  negative-degree cochain) and `Rep.ofMulActionValueEquiv`.
* `TateCohomology.completeSeam_comp_dualXIso_eq_norm` (the norm seam equals the
  `H`-norm on `k[H^1]`).
* `groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero` (unpacking `a ∈ ₙA`).

The genuinely-new degree-`-1` chain-Leibniz wrapper
`deflLayer_chainLeibniz_both_profinite_negOne` (deliverable 2) is deferred to the
child task; it consumes this cochain through the degree-generic core
`groupCohomology.cochainCup_delta_both_heart`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/CompatDeflLayerBothProfinite.lean`).
noncomputable local instance instFintypeOfFiniteCDLBPNegOne (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite

open TateCohomology ContinuousCohomology groupCohomology

universe u

variable {k H : Type u} [CommRing k] [Group H] [Finite H] [DecidableEq H]

/-- **Degree-`-1` norm-kernel value function.**  The equivariant value function on
`Fin 1 → H`-tuples given by `τ ↦ A.ρ (τ 0) a`.  Equivariance
`x (g • τ) = A.ρ g (x τ)` holds because `(g • τ) 0 = g * τ 0` and `A.ρ` is
multiplicative.  This is the `N = 0` value-function representative of the
norm-kernel element `a` (the degree-`-1` analog of `deflFiberSumFun`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) / cup:tate-explicit (p = -1): value fun of a ∈ ₙA
noncomputable def nkNegOneValueFun (A : Rep k H) (a : A) :
    Rep.EquivariantValueFun A (Fin (0 + 1) → H) :=
  ⟨fun τ => A.ρ (τ 0) a, by
    intro g τ
    change A.ρ ((g • τ) 0) a = A.ρ g (A.ρ (τ 0) a)
    have h0 : (g • τ) 0 = g * τ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [h0, map_mul, mul_apply_eq_comp]⟩

omit [Finite H] [DecidableEq H] in
/-- Values of `nkNegOneValueFun`: `τ ↦ A.ρ (τ 0) a` (the API consumers rewrite with instead
of unfolding the definition, PORT_STANDARD rule 3). -/
lemma nkNegOneValueFun_apply (A : Rep k H) (a : A) (τ : Fin (0 + 1) → H) :
    (nkNegOneValueFun A a : (Fin (0 + 1) → H) → A) τ = A.ρ (τ 0) a := rfl

/-- **Degree-`-1` norm-kernel negative cochain over the complete standard complex.**
The negative-factor cochain
`X_{-1} = (completeStandardComplex k H).X (Int.negSucc 0) ⟶ A` built from a
norm-kernel element `a ∈ A`, via the value-function description
`dualStandardComplexValueEquiv A 0` of the norm-kernel value function
`nkNegOneValueFun A a`.

This is the degree-`-1` (Tate `N = 0`) analog of `groupCohomology.deflNegCochain`; it
replaces the `[NeZero N]` complete-resolution value-function model with the
norm-kernel model of `groupCohomology.tateNegOneClass`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β): degree-(-1) norm-kernel negative cochain
noncomputable def nkNegOneCochain (A : Rep k H) (a : A) :
    (completeStandardComplex k H).X (Int.negSucc 0) ⟶ A :=
  (TateCohomology.dualStandardComplexValueEquiv A 0).symm (nkNegOneValueFun A a)

/-- **`nkNegOneCochain` factors through the permutation-module identification.**
`nkNegOneCochain A a = (dualStandardComplex_xIso k H 0).hom ≫ g`, where
`g = (ofMulActionValueEquiv A (Fin 1 → H)).symm (nkNegOneValueFun A a)` is the
`Rep`-morphism `k[H^1] ⟶ A` recovered from the value function.  This exposes the
composite `dualStandardComplex_xIso.hom` so the norm-seam identity
`completeSeam_comp_dualXIso_eq_norm` can be spliced in. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): value-fun cochain factorisation
lemma nkNegOneCochain_eq (A : Rep k H) (a : A) :
    nkNegOneCochain A a
      = (dualStandardComplex_xIso k H 0).hom
          ≫ (Rep.ofMulActionValueEquiv A (Fin (0 + 1) → H)).symm (nkNegOneValueFun A a) := by
  rw [nkNegOneCochain, dualStandardComplexValueEquiv, LinearEquiv.symm_trans_apply,
    Linear.homCongr_symm_apply, Iso.refl_inv, Category.comp_id]

/-- **The degree-`-1` norm-kernel cochain is a seam-cocycle.**  For a norm-kernel
element `a ∈ ₙA` (hypothesis `ha : N_H a = 0` via `normCoinvariantsToInvariants`),
the incoming (seam) differential annihilates `nkNegOneCochain A a`:

  `(completeStandardComplex k H).d (Int.negSucc 0 + 1) (Int.negSucc 0)
      ≫ nkNegOneCochain A a = 0`.

The incoming differential at the seam is the norm map `μ ∘ ε` on `k[H^1]`
(`completeSeam_comp_dualXIso_eq_norm`), so composing with the value-function
cochain and evaluating on a permutation-basis generator `single c 1` yields
`∑_h A.ρ (h * c 0) a`; the right-translation reindexing `σ = h * c 0` turns this
into `∑_σ A.ρ σ a`, which vanishes by the norm-kernel hypothesis. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β): degree-(-1) negative cochain is a cocycle
-- Length (~55 lines): necessary. One permutation-generator computation (`hnorm`: the norm
-- expands to a sum of translated generators, each evaluated by the value-function API
-- `nkNegOneValueFun_apply`, then a right-translation reindexing) and a three-rewrite assembly
-- through the landed seam identity `completeSeam_comp_dualXIso_eq_norm`. The reindexing is
-- `Fintype.sum_bijective` and the vanishing is
-- `groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero`,
-- both already general lemmas; nothing further to extract, the construction is the intended one
-- (value-function cochain), not circular.
theorem nkNegOneCochain_comp_d (A : Rep k H) (a : A)
    (ha : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k H).app A).hom a) = 0) :
    (completeStandardComplex k H).d (Int.negSucc 0 + 1) (Int.negSucc 0)
        ≫ nkNegOneCochain A a = 0 := by
  set g := (Rep.ofMulActionValueEquiv A (Fin (0 + 1) → H)).symm (nkNegOneValueFun A a) with hg
  -- Reduces to `norm ≫ g = 0`.
  have hnorm : (Rep.norm (Rep.ofMulAction k H (Fin (0 + 1) → H))).asHom ≫ g = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
    -- Evaluate the composite on the permutation generator `single c 1`.
    change g.hom ((Rep.norm (Rep.ofMulAction k H (Fin (0 + 1) → H))).asHom.hom
        (MonoidAlgebra.single c (1 : k))) = 0
    -- The norm expands to a sum of translated generators.
    rw [Rep.norm_apply]
    rw [Representation.norm, LinearMap.sum_apply, map_sum]
    -- Each summand `g (single (h • c) 1)` is the value `A.ρ ((h • c) 0) a`.
    have hval : ∀ h : H, g.hom ((Rep.ofMulAction k H (Fin (0 + 1) → H)).ρ h
          (MonoidAlgebra.single c (1 : k))) = A.ρ (h * c 0) a := by
      intro h
      rw [Representation.ofMulAction_single, hg,
        Rep.ofMulActionValueEquiv_symm_hom_single]
      rw [nkNegOneValueFun_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun h _ => hval h)]
    -- Reindex `σ = h * c 0` and apply the norm-kernel hypothesis.
    have hreindex : (∑ h : H, A.ρ (h * c 0) a) = ∑ σ : H, A.ρ σ a :=
      Fintype.sum_bijective (· * c 0) (Group.mulRight_bijective (c 0))
        (fun h => A.ρ (h * c 0) a) (fun σ => A.ρ σ a) (fun _ => rfl)
    rw [hreindex]
    exact groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero A a ha
  -- Assemble: the incoming differential is the norm seam `∂₀ = ε ≫ μ`
  -- (`d_zero_negOne`, defeq), whose composite with the value-function cochain is
  -- the `H`-norm on `k[H^1]` (`completeSeam_comp_dualXIso_eq_norm`).
  have key : TateCohomology.completeSeam k H ≫ nkNegOneCochain A a = 0 := by
    rw [nkNegOneCochain_eq, ← hg, ← Category.assoc,
      TateCohomology.completeSeam_comp_dualXIso_eq_norm, Category.assoc, hnorm, comp_zero]
  exact key

open MonoidalCategory

section DeflLayerBothNegOne

open groupCohomology TateCohomology ContinuousCohomology

-- As in `deflLayer_chainLeibniz_both` (`CompatPosDiscBothHeart.lean`), the assembly
-- is finite-group content over the complete standard resolution at `H = G ⧸ W`,
-- while the level-`W` pairing squares are consumed through `tensorCoeff_naturality`
-- (a profinite/topology section).  In the intended application `G` is a finite
-- quotient of the ambient profinite group, which carries these instances.
variable {G : Type u}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite G] [DecidableEq G]
  (S T : ShortComplex (Rep k G)) (C : Rep k G)
  (W : Subgroup G) [W.Normal] [DecidablePred (· ∈ W)] [Finite W]
  [DecidableEq (G ⧸ W)] [Finite (G ⧸ W)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite G] [DecidableEq G] [DecidablePred (· ∈ W)] [Finite W] [DecidableEq (G ⧸ W)] in
/-- **Level-`W` two-sided chain δ-Leibniz heart at Tate degree `-1`** (the `N = 0`
analog of `deflLayer_chainLeibniz_both`, `CompatPosDiscBothHeart.lean`).

Same shape as `deflLayer_chainLeibniz_both`, except the negative factor is
represented not by the `[NeZero N]` complete-resolution deflation cochain
`deflNegCochain` but by an **arbitrary degree-`Int.negSucc 0` cocycle** `bneg`
(`hbneg : ∂ bneg = 0`).  In the intended application `bneg` is the degree-`-1`
norm-kernel cochain `nkNegOneCochain` (its `N = 0` seam-cocycle property
`nkNegOneCochain_comp_d`), transported to the `⊥`-layer model by `botFwdCoeff`;
this heart is degree-generic in `bneg`, so it carries no `[NeZero N]`.

The negative connecting representatives `b_lift`/`b_conn` of `bneg` come from the
degree-generic snake step `groupCohomology.exists_connecting_cochain_datum` at
`p = Int.negSucc 0` (no `[NeZero N]`, as `exists_connecting_cochain_datum` takes an
arbitrary cocycle `a''`); the signed two-term `= coboundary` identity is then the
degree-generic core `groupCohomology.cochainCup_delta_both_heart` at `q' = Int.negSucc 0`
fed the supplied positive datum, `bneg`, and the level-`W` both-heart squares
`fixedTensorPairing_sq_both_left`/`_right`.  A thin, machine-checked composition
(no limits/colimits, no Leibniz re-derivation). -/
-- blueprint.tex cup:delta-both (a) / cup:tate (level-W two-sided chain heart, degree -1)
theorem deflLayer_chainLeibniz_both_negOne
    (hTW : (T.map (Rep.quotientToInvariantsFunctor (k := k) W)).ShortExact)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ
        = MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ
        = MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (D : groupCohomology.DiagonalApprox k (G ⧸ W))
    (bneg : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc 0) ⟶ Rep.quotientToInvariants T.X₃ W)
    (hbneg : (completeStandardComplex k (G ⧸ W)).d (Int.negSucc 0 + 1) (Int.negSucc 0)
        ≫ bneg = 0)
    (m : ℤ)
    (a_lift : (completeStandardComplex k (G ⧸ W)).X m ⟶ Rep.quotientToInvariants S.X₂ W)
    (a_conn : (completeStandardComplex k (G ⧸ W)).X (m + 1) ⟶ Rep.quotientToInvariants S.X₁ W)
    (a'' : (completeStandardComplex k (G ⧸ W)).X m ⟶ Rep.quotientToInvariants S.X₃ W)
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g W = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f W
        = (completeStandardComplex k (G ⧸ W)).d (m + 1) m ≫ a_lift) :
    ∃ (b_lift : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc 0) ⟶
          Rep.quotientToInvariants T.X₂ W)
      (b_conn : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc 0 + 1) ⟶
          Rep.quotientToInvariants T.X₁ W),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g W = bneg ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f W
          = (completeStandardComplex k (G ⧸ W)).d (Int.negSucc 0 + 1) (Int.negSucc 0) ≫ b_lift ∧
      (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = (m + 1) + Int.negSucc 0 by ring]) ≫
          groupCohomology.cochainCup D (fixedTensorPairing S.X₁ T.X₃ C φ_right W)
            (m + 1) (Int.negSucc 0) a_conn bneg)
        + (Int.negOnePow m : ℤ) •
          (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = m + (Int.negSucc 0 + 1) by ring]) ≫
            groupCohomology.cochainCup D (fixedTensorPairing S.X₃ T.X₁ C φ_left W)
              m (Int.negSucc 0 + 1) a'' b_conn)
        = (completeStandardComplex k (G ⧸ W)).d (m + Int.negSucc 0 + 1) (m + Int.negSucc 0) ≫
            groupCohomology.cochainCup D (fixedTensorPairing S.X₂ T.X₂ C φ W)
              m (Int.negSucc 0) a_lift b_lift := by
  obtain ⟨b_lift, b_conn, hgb, hfb⟩ :=
    groupCohomology.exists_connecting_cochain_datum
      (S := T.map (Rep.quotientToInvariantsFunctor (k := k) W)) hTW (Int.negSucc 0) bneg hbneg
  refine ⟨b_lift, b_conn, hgb, hfb, ?_⟩
  exact groupCohomology.cochainCup_delta_both_heart D
    (fixedRepMap S.X₁ S.X₂ S.f W) (fixedRepMap S.X₂ S.X₃ S.g W)
    (fixedRepMap T.X₁ T.X₂ T.f W) (fixedRepMap T.X₂ T.X₃ T.g W)
    (fixedTensorPairing S.X₂ T.X₂ C φ W)
    (fixedTensorPairing S.X₃ T.X₁ C φ_left W)
    (fixedTensorPairing S.X₁ T.X₃ C φ_right W)
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft W)
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright W)
    m (Int.negSucc 0) a_lift a_conn a''
    b_lift b_conn bneg
    hga hfa hgb hfb

end DeflLayerBothNegOne

section ProfiniteNegOne

open groupCohomology TateCohomology ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal
-- retired.
omit [TotallyDisconnectedSpace G] in
/-- **Profinite-ambient reconciliation of the degree-`-1` norm-kernel level-`W`
two-sided chain δ-Leibniz heart** (the `N = 0` analog of
`deflLayer_chainLeibniz_both_profinite`, `CompatDeflLayerBothProfinite.lean`).

Given profinite `S T C`, an open normal subgroup `W`, the ambient evaluation
pairings `φ`/`φ_left`/`φ_right` with squares `hleft`/`hright`, the level-`W`
short-exactness `hTW`, a diagonal approximation `D : DiagonalApprox ℤ (G ⧸ W)`, a
norm-kernel datum `(a, ha)` for `Rep.quotientToInvariants T.X₃ W` (`ha : N_{G ⧸ W} a = 0` via
`normCoinvariantsToInvariants`), and the bridge-model positive datum
`(a_lift, a_conn, a'', hga, hfa)` over `completeStandardComplex ℤ (G ⧸ W)` at
degree `m`, there exist the negative connecting representatives `b_lift`/`b_conn`
of the LANDED degree-`-1` norm-kernel cochain `nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a`
and the level-`W` signed two-term `= coboundary` chain identity at `Int.negSucc 0`,
**all in the `G ⧸ W`-ambient model**.

This is the profinite instantiation of `deflLayer_chainLeibniz_both_negOne` at
ambient `H := G ⧸ W`, subgroup `⊥`, reconciled back to the `G ⧸ W`-model via the
`⊥`-layer transport primitives `botFwdCoeff`/`botBwdCoeff`
(`CompatDeflLayerBothProfinite.lean`).  The `⊥`-layer negative cochain is
`botFwdCoeff (nkNegOneCochain (Rep.quotientToInvariants T.X₃ W) a)` — a cocycle because
`botFwdCoeff` commutes with the differential (`botFwdCoeff_d_comp`) and
`nkNegOneCochain` is a seam-cocycle (`nkNegOneCochain_comp_d`) — so no genuinely-new
negative-cochain transport lemma is needed: the forward transport of the LANDED
cochain is *definitionally* the heart's negative cochain, and the reconciliation
collapses to the `botFwdCoeff`/`botBwdCoeff` round-trip. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (degree -1)
-- Length (~56 lines): necessary. The cocycle property of the transported cochain (`hbneg`,
-- via `botFwdCoeff_d_comp` and `nkNegOneCochain_comp_d`), one instantiation of
-- `deflLayer_chainLeibniz_both_negOne` (16 lines of arguments) and three transports through the
-- injective `botFwdCoeff`, each a chain of named `botFwdCoeff_*` lemmas of
-- `CompatDeflLayerBotRelabel`. Same shape as the positive-degree sibling
-- `deflLayer_chainLeibniz_both_profinite`; nothing to extract, not circular.
theorem deflLayer_chainLeibniz_both_profinite_negOne
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (W : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ (W : Subgroup G))]
    (hTW : (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ
        = MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ
        = MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (D : groupCohomology.DiagonalApprox ℤ (G ⧸ (W : Subgroup G)))
    (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
    (ha : (TateCohomology.normCoinvariantsToInvariants
            (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
            (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
              (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0)
    (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift) :
    ∃ (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0)
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc 0 + 1)
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G)),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
          = nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
              (Int.negSucc 0 + 1) (Int.negSucc 0) ≫ b_lift ∧
      (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = (m + 1) + Int.negSucc 0 by ring]) ≫
          groupCohomology.cochainCup D
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
            (m + 1) (Int.negSucc 0) a_conn
            (nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a))
        + (Int.negOnePow m : ℤ) •
          (eqToHom (by rw [show (m + Int.negSucc 0 + 1 : ℤ) = m + (Int.negSucc 0 + 1) by ring]) ≫
            groupCohomology.cochainCup D
              (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
              m (Int.negSucc 0 + 1) a'' b_conn)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
              (m + Int.negSucc 0 + 1) (m + Int.negSucc 0) ≫
            groupCohomology.cochainCup D
              (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
              m (Int.negSucc 0) a_lift b_lift := by
  -- The `⊥`-layer negative cochain is the forward transport of the LANDED cochain.
  set bneg := botFwdCoeff
      (nkNegOneCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a) with hbneg_def
  -- It is a cocycle: `botFwdCoeff` commutes with `∂`, and `nkNegOneCochain` is a
  -- seam-cocycle (`nkNegOneCochain_comp_d`).
  have hbneg : (completeStandardComplex ℤ ((G ⧸ (W : Subgroup G)) ⧸
        (⊥ : Subgroup (G ⧸ (W : Subgroup G))))).d (Int.negSucc 0 + 1) (Int.negSucc 0)
        ≫ bneg = 0 := by
    -- `botFwdCoeff` is `ℤ`-linear, so it sends `0` to `0`.
    have hz : botFwdCoeff (0 : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
        (Int.negSucc 0 + 1) ⟶ Rep.quotientToInvariants T.X₃ (W : Subgroup G)) = 0 := by
      have h := botFwdCoeff_zsmul (A := Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (n := Int.negSucc 0 + 1) (0 : ℤ) (0 : _)
      simp only [zero_zsmul] at h
      exact h
    rw [hbneg_def, ← botFwdCoeff_d_comp,
      nkNegOneCochain_comp_d (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) a ha]
    exact hz
  -- Instantiate the degree-`-1` finite-ambient heart at ambient `H := G ⧸ W`,
  -- subgroup `⊥`, feeding the forward-transported positive datum and `bneg`.
  have hbuild := deflLayer_chainLeibniz_both_negOne
    (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)))
    (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)))
    (Rep.quotientToInvariants C (W : Subgroup G)) (⊥ : Subgroup (G ⧸ (W : Subgroup G)))
    (botLayer_shortExact T W hTW)
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft (W : Subgroup G))
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright (W : Subgroup G))
    D.botRelabel bneg hbneg m
    (botFwdCoeff a_lift) (botFwdCoeff a_conn) (botFwdCoeff a'')
    (botFwdCoeff_sq_hga (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) a_lift a'' hga)
    (botFwdCoeff_sq_hfa (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) a_conn a_lift hfa)
  obtain ⟨bH_lift, bH_conn, hgbH, hfbH, hEH⟩ := hbuild
  refine ⟨botBwdCoeff bH_lift, botBwdCoeff bH_conn, ?_, ?_, ?_⟩
  · -- (hgb) `b_lift` lifts the LANDED norm-kernel cochain; its forward transport
    -- is `bneg` *definitionally*, so this collapses to `hgbH`.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_comp, botFwdCoeff_botBwdCoeff]
    exact hgbH
  · -- (hfb) `b_conn` is the negative connecting representative.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_comp, botFwdCoeff_botBwdCoeff, botFwdCoeff_d_comp,
      botFwdCoeff_botBwdCoeff]
    exact hfbH
  · -- (E) the level-`W` signed two-term `= coboundary` identity.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_add, botFwdCoeff_zsmul, botFwdCoeff_d_comp,
      botFwdCoeff_eqToHom_comp (i := m + Int.negSucc 0 + 1) (j := (m + 1) + Int.negSucc 0)
        (by ring),
      botFwdCoeff_eqToHom_comp (i := m + Int.negSucc 0 + 1) (j := m + (Int.negSucc 0 + 1))
        (by ring),
      botFwdCoeff_cochainCup, botFwdCoeff_cochainCup, botFwdCoeff_cochainCup,
      botFwdCoeff_botBwdCoeff, botFwdCoeff_botBwdCoeff]
    exact hEH

end ProfiniteNegOne

end ContinuousCohomology
