/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatNegDiscReprBridge


/-!
# B-repr common representative layer `W`
(task `dual-5-2-2-4-3-compat-lc-3-3-1-2-3`)

Final combining piece of B-repr.  It ties together, at a **single open normal
layer `W`**, the two factor representatives extracted by the positive and
negative children:

* the positive continuous-cocycle bundle `(z'', z, x)` of
  `tateProfinite_posDisc_contRepr` (`CompatPosDiscRepr.lean`, child `…-2-1`), read
  off at `W` via the `W`-selection lemma `exists_posBundle_commonLayer`;
* the negative deflation-thread representative of
  `tateProfinite_negDisc_layerRepr` (`CompatNegDiscReprBridge.lean`, child
  `…-2-2`), a complete-standard-resolution cocycle on `Rep.quotientToInvariants T.X₃ W`
  identifying the `tateProfiniteπ`-projection of `α` onto `G ⧸ W` with a
  finite-layer `tateNegClass`.

The chosen `W ≤ U_α` is finer than the negative deflation layer `U_α` **and**
than the common value-stabilizer of `z, ∂z, x` (so all three positive cochains
are `W`-valued and `W`-coset-constant).  **No `W`-invariant short exact sequence
for `S` is constructed** — `W` only names representatives; this is the whole
point of route (1) of blueprint `prop:profinite-cup-compat` (v'-β).

Because the finite-layer bridge `tateProfinite_negDisc_layerRepr` is
layer-generic (it holds for *any* open normal layer `U`), the negative
representative at `W` is obtained by applying that bridge directly at the chosen
`W`; the deflation-thread inflation `G ⧸ W ↠ G ⧸ U_α` is exactly the content of
that bridge and needs no separate step.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β) proof body (choice of a
common finer layer `W`) and `profinite-cup:cts-delta`.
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
/-- **B-repr common representative layer `W`**
(`prop:profinite-cup-compat` (v'-β) common finer layer, `profinite-cup:cts-delta`).

For the positive factor: `S` short exact of **discrete** `Rep ℤ G`-modules,
degree `1 ≤ m`, and any class `ahat : tateProfinite S.X₃ m` (`Ab`-level).
For the negative factor: any `T : ShortComplex (Rep ℤ G)`, degree
`q - 1 = Int.negSucc N ≤ -2`, a negative deflation layer `U_α`, and any class
`α : tateProfinite T.X₃ (Int.negSucc N)`.

Produces a single **open normal `W ≤ U_α`** together with:

* the positive continuous representatives `z'', z, x` (from
  `tateProfinite_posDisc_contRepr`) with the class-identification
  `ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`, the lift
  `S.g ∘ z = z''`, the cochain relation `S.f ∘ x = ∂z`, and the cocycle
  condition on `x`;
* the `W`-continuity witnesses of `z`, `∂z`, `x` (each is `W`-coset-constant and
  `W`-fixed-valued, so `z, ∂z` are `(S.X₂)^W`-valued and `x` is `(S.X₁)^W`-valued
  at level `W`);
* the negative representative at `W`: a complete-standard-resolution cocycle
  value function `y` on `Rep.quotientToInvariants T.X₃ W` with
  `tateProfiniteπ T.X₃ (Int.negSucc N) hi W α = tateNegClass (Rep.quotientToInvariants T.X₃ W) N y`.

No `W`-invariant short exact sequence for `S` is built. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) common finer layer + profinite-cup:cts-delta
theorem exists_Brepr_commonLayer
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁)
    (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (T : ShortComplex (Rep ℤ G)) (N : ℕ) [NeZero N]
    (hi : (Int.negSucc N : ℤ) ≤ 0) (U_α : OpenNormalSubgroup G)
    (α : tateProfinite T.X₃ (Int.negSucc N)) :
    ∃ (W : OpenNormalSubgroup G), W ≤ U_α ∧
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
        -- Negative representative at the single layer `W`.
        ∃ (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                  (Fin (N + 1) → G ⧸ (W : Subgroup G)))
          (hy : TateCohomology.IsCompleteResolutionCocycle
                  (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y),
          (tateProfiniteπ T.X₃ (Int.negSucc N) hi W).hom α
            = groupCohomology.tateNegClass (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                N y hy := by
  classical
  -- Positive continuous-cocycle bundle (child `…-2-1`).
  obtain ⟨z'', hz'', z, hlift, x, hx, hxv, hahat⟩ :=
    tateProfinite_posDisc_contRepr S hSE hd₁ hd₂ hd₃ m hm hmn ahat
  -- Common finer layer `W ≤ U_α` for the positive cochains (child `…-2-3` step 1).
  -- The ℕ-generic `W`-selection lemma is applied at the native degrees
  -- `m.toNat` (for `z`) and `(m+1).toNat` (for `∂z`, `x`); it uses no relation
  -- between the two indices, sidestepping the `(up ℕ).next` GOTCHA.
  obtain ⟨W, hWU, hcz, hcdz, hcx⟩ :=
    exists_posBundle_commonLayer S U_α z
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z) x
  -- Negative deflation-thread representative read at the single layer `W`
  -- (child `…-2-2`, layer-generic bridge applied at `W ≤ U_α`).
  obtain ⟨y, hy, hyclass⟩ := tateProfinite_negDisc_layerRepr T N hi W α
  exact ⟨W, hWU, z'', hz'', z, hlift, x, hx, hxv, hahat, hcz, hcdz, hcx, y, hy, hyclass⟩

end ContinuousCohomology
