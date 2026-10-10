/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatNegDiscReprBridge


/-!
# B-repr common representative layer `W` — degree `-1` (norm-kernel) twin
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-3-2-1-1`)

The `N = 0` (Tate degree `-1`) twin of `exists_Brepr_commonLayer`
(`CompatCommonLayer.lean`).  At degree `-1` the negative factor cannot be
represented through the complete-resolution value-function model
`groupCohomology.tateNegClass` / `IsCompleteResolutionCocycle` — that model carries
`[NeZero N]` and is invalid at `N = 0` (see
`CFT/Foundations/TateNegModel.lean:707-713`).  Instead the degree-`-1` class is
represented through the **norm-kernel** model `groupCohomology.tateNegOneClass`
(`CFT/Cup/TateExplicit.lean`): a norm-kernel element `a ∈ ₙ(T.X₃^W)` (i.e.
`N_{G⧸W} a = 0`, encoded via `normCoinvariantsToInvariants`) whose class
`tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha` equals the layer projection
`tateProfiniteπ T.X₃ (-1) hi W α`.

The **positive** side is untouched (the positive factor lives at degree
`1 ≤ m`, where all `NeZero` instances hold), so the positive continuous-cochain
bundle `(z'', z, x)` and the common-finer-layer selection are reused verbatim
from `exists_Brepr_commonLayer`
(`tateProfinite_posDisc_contRepr` + `exists_posBundle_commonLayer`).  The negative
representative at the chosen layer `W` is read off through the already-existing
layer-generic degree-`-1` bridge `tateProfinite_negOneDisc_layerRepr`
(`CompatNegDiscReprBridge.lean`).

No `W`-invariant short exact sequence for `S` is constructed; `W` only names
representatives (route (1) of blueprint `prop:profinite-cup-compat` (v'-β)).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0, matching the B-repr `variable {G : Type}`
-- GOTCHA).
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

open scoped Classical in
/-- **B-repr common representative layer `W`, degree `-1` (norm-kernel model)**
(`prop:profinite-cup-compat` (v'-β) common finer layer, `profinite-cup:cts-delta`).

The `N = 0` twin of `exists_Brepr_commonLayer`.  For the positive factor: `S`
short exact of **discrete** `Rep ℤ G`-modules, degree `1 ≤ m`, and any class
`ahat : tateProfinite S.X₃ m` (`Ab`-level).  For the negative factor: any
`T : ShortComplex (Rep ℤ G)`, degree `q - 1 = -1`, and any class
`α : tateProfinite T.X₃ (-1)`.

Produces a single **open normal `W`** together with:

* the positive continuous representatives `z'', z, x` (from
  `tateProfinite_posDisc_contRepr`) with the class-identification
  `ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`, the lift
  `S.g ∘ z = z''`, the cochain relation `S.f ∘ x = ∂z`, and the cocycle
  condition on `x`;
* the `W`-continuity witnesses of `z`, `∂z`, `x`;
* the negative representative at `W` in the **norm-kernel** model: an element
  `a ∈ (Rep.quotientToInvariants T.X₃ W)` with the norm-kernel hypothesis `ha`
  (`N_{G⧸W} a = 0`) such that
  `tateProfiniteπ T.X₃ (-1) hi W α = tateNegOneClass (Rep.quotientToInvariants T.X₃ W) a ha`.

Unlike `exists_Brepr_commonLayer` there is no `U_α` layer to refine below: the
degree-`-1` bridge `tateProfinite_negOneDisc_layerRepr` is layer-generic, so the
negative representative is read directly at the positive common layer `W`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) common finer layer + profinite-cup:cts-delta
theorem exists_Brepr_commonLayer_negOne
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁)
    (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (T : ShortComplex (Rep ℤ G)) (hi : (-1 : ℤ) ≤ 0)
    (UT : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (-1)) :
    ∃ (W : OpenNormalSubgroup G) (_hWU : (W : Subgroup G) ≤ (UT : Subgroup G)),
      ∃ (z'' : contCochainSubmodule S.X₃ m.toNat)
        (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
          ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
        (z : contCochainSubmodule S.X₂ m.toNat)
        (_hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
        (x : contCochainSubmodule S.X₁ (m + 1).toNat)
        (_hx : ∀ g, S.f.hom (x.val g) =
          (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
        (_hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
          ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0),
        ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
                 (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'') ∧
        -- `W`-continuity of the positive cochains `z`, `∂z`, `x`.
        ((∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
          ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ) ∧
        ((∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) →
            (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val (σ * u)
              = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ) ∧
          ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W →
            S.X₂.ρ g ((((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ)
              = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ) ∧
        ((∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
          ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) ∧
        -- Negative representative at the single layer `W` (norm-kernel model).
        ∃ (a : Rep.quotientToInvariants T.X₃ (W : Subgroup G))
          (ha : (TateCohomology.normCoinvariantsToInvariants
                  (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom
                  (((Rep.coinvariantsMk ℤ (G ⧸ (W : Subgroup G))).app
                      (Rep.quotientToInvariants T.X₃ (W : Subgroup G))).hom a) = 0),
          (tateProfiniteπ T.X₃ (-1) hi W).hom α
            = groupCohomology.tateNegOneClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              a ha := by
  classical
  -- Positive continuous-cocycle bundle (reused verbatim from `exists_Brepr_commonLayer`).
  obtain ⟨z'', hz'', z, hlift, x, hx, hxv, hahat⟩ :=
    tateProfinite_posDisc_contRepr S hSE hd₁ hd₂ hd₃ m hm hmn ahat
  -- Common finer layer `W ≤ UT` for the positive cochains, applied at the native
  -- degrees `m.toNat` (for `z`) and `(m+1).toNat` (for `∂z`, `x`).  The degree-`-1`
  -- negative bridge is layer-generic, so no *negative* layer bounds `W`; the layer is
  -- refined below the trivializing layer `UT` of `T` (as needed by the level-`W`
  -- short-exactness of the deflation-thread chain-Leibniz producer).
  obtain ⟨W, hWU, hcz, hcdz, hcx⟩ :=
    exists_posBundle_commonLayer S UT z
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z) x
  -- Negative norm-kernel representative read at the single layer `W`
  -- (layer-generic degree-`-1` bridge applied at `W`).
  obtain ⟨a, ha, hyclass⟩ := tateProfinite_negOneDisc_layerRepr T hi W α
  exact ⟨W, hWU, z'', hz'', z, hlift, x, hx, hxv, hahat, hcz, hcdz, hcx, a, ha, hyclass⟩

end ContinuousCohomology
