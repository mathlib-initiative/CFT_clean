/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.HomComplexConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.TensorCoeffNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationFiberSum


/-!
# Connecting-representative cochain data over the complete standard resolution

`profinite-cup-8-5-1-1` (sub-piece (A1) of `profinite-cup-8-5-1`, part (A) of the
`[C2 fix]` of `profinite-cup-8-5`; clause (iv), first-variable f.g. Tate branch of
`prop:profinite-cup-compat`, blueprint.tex).

The chain-level Leibniz HEART `groupCohomology.cochainCup_delta_both_heart`
(`CFT/Cup/Cochain.lean`) consumes, for the *first (negative) factor* of a short
exact sequence `S : 0 → A₁ → A₂ → A₃ → 0` of `H`-modules (`H` finite), a triple of
cochains over `X_• = completeStandardComplex k H`

* `a_lift : X_p ⟶ S.X₂`, `a_conn : X_{p+1} ⟶ S.X₁`, `a'' : X_p ⟶ S.X₃`

together with the two *connecting-representative squares*

* `hga : a_lift ≫ S.g = a''`,
* `hfa : a_conn ≫ S.f = ∂ a_lift = (X).d (p+1) p ≫ a_lift`.

This file isolates the **generic construction** of `a_lift`/`a_conn` from an
arbitrary *cocycle* `a''` (i.e. `(X).d (p+1) p ≫ a'' = 0`) over any short exact
sequence.  This is exactly the finite-layer snake construction already performed
inline in `groupCohomology.linearYonedaCupHomology_delta_left`
(`CFT/Cup/HomComplexConnecting.lean`, `≈L478–497`): a *lift* of `a''` along the
degreewise surjection `S.g` (via projectivity of `X_p`,
`groupCohomology.completeStandardComplex_X_projective`) followed by a *pullback* of
`∂ a_lift` along the mono `S.f` (via exactness, `ShortComplex.Exact.liftFromProjective`).

The concrete deflation-thread cochain `a''` (the deflated negative Tate cocycle
value function `deflFiberSumFun`/`xOfZ`/`deflZ` transported to a morphism
`X_p ⟶ Rep.quotientToInvariants SA.X₃ W`) — the *model-bridge*-heavy piece — is supplied by the
follow-up child and plugged into `exists_connecting_cochain_datum` here.

## Reuse

No new Leibniz/limit/colimit machinery is introduced: the projectivity instance,
the lift/pullback API, and the short-exactness API are all consumed from
`groupCohomology.HomComplexConnecting` and Mathlib.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (TechDebt.md Part II).
noncomputable local instance instFintypeOfFiniteCLC (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

open TateCohomology

local notation3 "X" => completeStandardComplex k G

/-- **Connecting-representative cochain datum over the complete standard resolution**
(`profinite-cup-8-5-1-1`, the generic snake step of `cup:delta-both`(a)).

For a short exact sequence `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` of `G`-modules and a
degree-`p` *cocycle* `a'' : X_p ⟶ S.X₃` of the `Hom`-cochain complex (i.e.
`(X).d (p+1) p ≫ a'' = 0`), there exist a lift `a_lift : X_p ⟶ S.X₂` of `a''`
along `S.g` and a connecting representative `a_conn : X_{p+1} ⟶ S.X₁` with

* `a_lift ≫ S.g = a''` (`hga`),
* `a_conn ≫ S.f = (X).d (p+1) p ≫ a_lift = ∂ a_lift` (`hfa`).

These are precisely the `a`-slots consumed by
`groupCohomology.cochainCup_delta_both_heart`.  The construction is the finite-layer
snake: `a_lift` is the lift along the epi `S.g` guaranteed by projectivity of the
free term `X_p`, and `a_conn` is the pullback of `∂ a_lift` along the mono `S.f`
guaranteed by exactness (`∂ a_lift ≫ S.g = ∂(a'' ) = 0`).  This mirrors the inline
derivation in `groupCohomology.linearYonedaCupHomology_delta_left`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) / cup:delta-both(a): connecting-rep snake datum
theorem exists_connecting_cochain_datum {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (p : ℤ) (a'' : (X).X p ⟶ S.X₃)
    (hcocycle : (X).d (p + 1) p ≫ a'' = 0) :
    ∃ (a_lift : (X).X p ⟶ S.X₂) (a_conn : (X).X (p + 1) ⟶ S.X₁),
      a_lift ≫ S.g = a'' ∧ a_conn ≫ S.f = (X).d (p + 1) p ≫ a_lift := by
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  -- Lift `a''` along the epi `S.g`, using projectivity of the free term `X_p`.
  set a_lift : (X).X p ⟶ S.X₂ := Projective.factorThru a'' S.g with ha_lift
  have hga : a_lift ≫ S.g = a'' := Projective.factorThru_comp a'' S.g
  -- `∂ a_lift` is annihilated by `S.g` because `a''` is a cocycle.
  have hdg : ((X).d (p + 1) p ≫ a_lift) ≫ S.g = 0 := by
    rw [Category.assoc, hga]; exact hcocycle
  -- Pull `∂ a_lift` back along the mono `S.f`, using exactness + projectivity of `X_{p+1}`.
  refine ⟨a_lift, hS.exact.liftFromProjective ((X).d (p + 1) p ≫ a_lift) hdg, hga, ?_⟩
  exact hS.exact.liftFromProjective_comp ((X).d (p + 1) p ≫ a_lift) hdg

/-!
## Concrete negative-degree cochain datum from a value function

`profinite-cup-8-5-1-1` (sub-piece A1): supply the *concrete* negative-degree
connecting-representative cochain data from a complete-resolution **cocycle value
function** over the third term of a short exact sequence, so that the deflation
thread's transversal fibre-sum representative `deflFiberSumFun` plugs in directly.

The negative degree is `p = Int.negSucc N = -1-N` (`= i-1` with `i = -N ≤ 0`); at
that degree the term of `completeStandardComplex k H` is the dual term
`(dualStandardComplex k H).X N` (`completeStandardComplex.X_negSucc`, defeq), so a
cochain `X_p ⟶ B` is exactly a value function via
`TateCohomology.dualStandardComplexValueEquiv`, and the complete-resolution
cocycle condition `IsCompleteResolutionCocycle` is *definitionally* the vanishing
of the incoming dual differential — matching the `hcocycle` slot of
`exists_connecting_cochain_datum`.
-/

section ValueFun

open TateCohomology ContinuousCohomology

variable {k H : Type u} [CommRing k] [Group H] [Finite H] [DecidableEq H]

/-- **Value-function cocycle bridge over the complete standard resolution.**
For `N ≥ 1`, the value function `x` is a complete-resolution cocycle
(`IsCompleteResolutionCocycle B N x`) exactly when the corresponding negative-degree
cochain `(dualStandardComplexValueEquiv B N).symm x : X_{-1-N} ⟶ B` is annihilated by
the incoming differential `∂ = (completeStandardComplex k H).d (-N) (-1-N)`
(`= (dualStandardComplex).d (N-1) N` via `X_negSucc`/`d_negSucc`).  This is the
faithfulness bridge between `IsCompleteResolutionCocycle` and the `hcocycle` slot of
`exists_connecting_cochain_datum`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — cocycle ↔ ∂-vanishing on the complete complex
theorem d_comp_dualValueEquiv_symm_eq_zero {B : Rep k H} (N : ℕ) [NeZero N]
    (x : Rep.EquivariantValueFun B (Fin (N + 1) → H))
    (hx : TateCohomology.IsCompleteResolutionCocycle B N x) :
    (completeStandardComplex k H).d (Int.negSucc N + 1) (Int.negSucc N) ≫
        (TateCohomology.dualStandardComplexValueEquiv B N).symm x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 :=
    ⟨N - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))).symm⟩
  have hidx : (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m := by
    rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
  rw [hidx, completeStandardComplex.d_negSucc]
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) (by simp)
  have hcyc : (dualStandardComplex k H).d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1) ≫
      (TateCohomology.dualStandardComplexValueEquiv B (m + 1)).symm x = 0 :=
    (TateCohomology.isCompleteResolutionCocycle_iff B (m + 1) x).mp hx
  rwa [hprev] at hcyc

/-- **Concrete connecting-representative cochain datum from a cocycle value function**
(`profinite-cup-8-5-1-1`, A1).  Specialises the generic snake step
`exists_connecting_cochain_datum` to `a''` in value-function form at negative Tate
degree `p = -1-N`.  Given a short exact sequence `S` of `H`-modules (`H` finite) and
a complete-resolution cocycle value function `x` over `S.X₃`, produces the lift
`a_lift` and connecting representative `a_conn` with the two defining squares. -/
-- blueprint.tex prop:profinite-cup-compat (iv) / cup:delta-both(a): value-function connecting datum
theorem exists_connecting_cochain_datum_valueFun
    {S : ShortComplex (Rep k H)} (hS : S.ShortExact) (N : ℕ) [NeZero N]
    (x : Rep.EquivariantValueFun S.X₃ (Fin (N + 1) → H))
    (hx : TateCohomology.IsCompleteResolutionCocycle S.X₃ N x) :
    ∃ (a_lift : (completeStandardComplex k H).X (Int.negSucc N) ⟶ S.X₂)
      (a_conn : (completeStandardComplex k H).X (Int.negSucc N + 1) ⟶ S.X₁),
      a_lift ≫ S.g = (TateCohomology.dualStandardComplexValueEquiv S.X₃ N).symm x ∧
      a_conn ≫ S.f =
        (completeStandardComplex k H).d (Int.negSucc N + 1) (Int.negSucc N) ≫ a_lift :=
  exists_connecting_cochain_datum hS (Int.negSucc N)
    ((TateCohomology.dualStandardComplexValueEquiv S.X₃ N).symm x)
    (d_comp_dualValueEquiv_symm_eq_zero N x hx)

end ValueFun

section DeflFiberSum

open TateCohomology ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]
  [DecidableEq (G ⧸ U)] [Finite (G ⧸ U)] (N : ℕ) [NeZero N]
  (x : Rep.EquivariantValueFun A (Fin (N + 1) → G))

/-- **The concrete deflation-thread negative cochain `a''`** at `H = G ⧸ U`
(`profinite-cup-8-5-1-1`, A1): the transversal fibre-sum representative
`deflFiberSumFun A U N x` (`CFT/ProfiniteCup/DeflationFiberSum.lean`) viewed as a
negative-degree cochain `X_{-1-N} ⟶ Rep.quotientToInvariants A U` of the complete standard
resolution via the value-function equivalence `dualStandardComplexValueEquiv`
(`X_negSucc`).  This is the `a''`-slot the heart lemma
`cochainCup_delta_both_heart` consumes for the first (negative) factor, and its
Tate class is identified by `deflation_tateNegClass_deflFiberSumFun`. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2) / cup:delta-both(a): deflation-thread a''
noncomputable def deflNegCochain :
    (completeStandardComplex k (G ⧸ U)).X (Int.negSucc N) ⟶
      Rep.quotientToInvariants A U :=
  (TateCohomology.dualStandardComplexValueEquiv (Rep.quotientToInvariants A U) N).symm
    (ContinuousCohomology.deflFiberSumFun A U N x)

omit [DecidablePred (· ∈ U)] in
/-- **The concrete deflation-thread negative cochain is a cocycle** over the
complete standard resolution: `∂ a'' = 0`.  Immediate from
`d_comp_dualValueEquiv_symm_eq_zero` and the deflated cocycle condition
`isCompleteResolutionCocycle_deflFiberSumFun`. -/
-- blueprint.tex profinite-cohom:deflation-chain (fibre sum is a cocycle) / cup:delta-both(a)
theorem deflNegCochain_comp_d
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x) :
    (completeStandardComplex k (G ⧸ U)).d (Int.negSucc N + 1) (Int.negSucc N) ≫
        deflNegCochain A U N x = 0 :=
  d_comp_dualValueEquiv_symm_eq_zero N (ContinuousCohomology.deflFiberSumFun A U N x)
    (ContinuousCohomology.isCompleteResolutionCocycle_deflFiberSumFun A U N x hx)

omit [DecidablePred (· ∈ U)] in
/-- **Deflation-thread connecting-representative cochain datum**
(`profinite-cup-8-5-1-1`, A1 — the deliverable).  For the deflated short exact
sequence `S` of `(G ⧸ U)`-modules whose third term is `Rep.quotientToInvariants A U`, and a
complete-resolution cocycle value function `x` over `A`, produces the concrete
negative-degree datum `a_lift`/`a_conn` with `a'' = deflNegCochain A U N x` and the
two defining squares `hga`/`hfa` consumed by `cochainCup_delta_both_heart`.

The short exact sequence is presented with its third term *held defeq* to
`Rep.quotientToInvariants A U` (as it is in the deflated SES) by taking
`S.X₃ = Rep.quotientToInvariants A U`
directly; `S.X₁`/`S.X₂`/`S.f`/`S.g` are the remaining SES data.  This is a thin
specialisation of `exists_connecting_cochain_datum` fixing `a''` to be the
deflation-thread representative. -/
-- blueprint.tex prop:profinite-cup-compat (iv) / cup:delta-both(a): deflation-thread datum
theorem exists_connecting_cochain_datum_deflFiberSum
    {S : ShortComplex (Rep k (G ⧸ U))} (hS : S.ShortExact)
    (hg : S.X₃ = Rep.quotientToInvariants A U)
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x) :
    ∃ (a_lift : (completeStandardComplex k (G ⧸ U)).X (Int.negSucc N) ⟶ S.X₂)
      (a_conn : (completeStandardComplex k (G ⧸ U)).X (Int.negSucc N + 1) ⟶ S.X₁),
      a_lift ≫ S.g = deflNegCochain A U N x ≫ eqToHom hg.symm ∧
      a_conn ≫ S.f =
        (completeStandardComplex k (G ⧸ U)).d (Int.negSucc N + 1) (Int.negSucc N) ≫
          a_lift := by
  refine exists_connecting_cochain_datum hS (Int.negSucc N)
    (deflNegCochain A U N x ≫ eqToHom hg.symm) ?_
  rw [← Category.assoc, deflNegCochain_comp_d A U N x hx, zero_comp]

end DeflFiberSum

end groupCohomology

namespace ContinuousCohomology

open CategoryTheory MonoidalCategory TateCohomology ContinuousCohomology

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Level-`W` tensor pairing** (`profinite-cup-8-5-1-2`, sub-piece (A2)).

For a pairing `φ : A ⊗ B ⟶ C` of discrete `G`-modules and an open normal
`W ⊴ G`, the induced level-`W` pairing on the `W`-fixed layer,
`A^W ⊗ B^W ⟶ C^W`, obtained by first mapping the tensor of fixed points into
`(A ⊗ B)^W` via `tensorCoeff` and then applying the layer coefficient map
`fixedRepMap` of `φ`.  This is the level-`W` restriction consumed as `φ^W` by the
delta-LEFT chain heart `groupCohomology.cochainCup_delta_left_heart`
(`profinite-cup-8-5-1-4`) when assembling the first-variable δ-Leibniz identity
`profiniteCup_compat_delta_fst_fg`.  It packages exactly the composite
`tensorCoeff A B W ≫ fixedRepMap (A ⊗ B) C φ W` used inside
`profiniteLayerCup_coeff_naturality`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (level-W restriction of a tensor pairing)
@[implicit_reducible]
noncomputable def fixedTensorPairing (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (W : Subgroup G) [W.Normal] :
    (Rep.quotientToInvariants A W ⊗ Rep.quotientToInvariants B W) ⟶ Rep.quotientToInvariants C W :=
  tensorCoeff A B W ≫ fixedRepMap (A ⊗ B) C φ W

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Level-`W` left SES-valued pairing-compatibility square** (`hφ'^W`;
`profinite-cup-8-5-1-2`, sub-piece (A2)).

From the ambient (discrete-module) SES-valued square
`hφ' : (SA.f ⊗ 𝟙 B) ≫ φ_mid = φ' ≫ SC.f` — the first square of the middle
pairing `φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂` and the first-variable pairing datum
`φ' : SA.X₁ ⊗ B ⟶ SC.X₁` — the level-`W` square consumed by
`groupCohomology.cochainCup_delta_left_heart` holds:

  `(fixedRepMap SA.f W ⊗ 𝟙 (Rep.quotientToInvariants B W)) ≫ φ_mid^W = φ'^W ≫ fixedRepMap SC.f W`.

Pure monoidal/`tensorHom` naturality: `tensorCoeff_naturality`
(`CFT/ProfiniteCup/Compat.lean`) plus `fixedRepMap_comp` functoriality and the
ambient square, mirroring the `hsq` step of
`profiniteLayerCup_coeff_naturality`.  No limits, no connecting maps. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (level-W left SES square hφ'^W)
theorem fixedTensorPairing_sq_left {SA SC : ShortComplex (Rep k G)} (B : Rep k G)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (W : Subgroup G) [W.Normal] :
    MonoidalCategory.tensorHom (fixedRepMap SA.X₁ SA.X₂ SA.f W) (𝟙 (Rep.quotientToInvariants B W)) ≫
        fixedTensorPairing SA.X₂ B SC.X₂ φ_mid W
      = fixedTensorPairing SA.X₁ B SC.X₁ φ' W ≫ fixedRepMap SC.X₁ SC.X₂ SC.f W := by
  simp only [fixedTensorPairing]
  rw [show (𝟙 (Rep.quotientToInvariants B W)) = fixedRepMap B B
      (𝟙 B) W from (fixedRepMap_id B W).symm,
    ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hφ',
    fixedRepMap_comp, ← Category.assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Level-`W` right SES-valued pairing-compatibility square** (`hφ''^W`;
`profinite-cup-8-5-1-2`, sub-piece (A2)).

From the ambient (discrete-module) SES-valued square
`hφ'' : φ_mid ≫ SC.g = (SA.g ⊗ 𝟙 B) ≫ φ''` — the second square of the middle
pairing and the third-variable pairing datum `φ'' : SA.X₃ ⊗ B ⟶ SC.X₃` — the
level-`W` square consumed by `groupCohomology.cochainCup_delta_left_heart` holds:

  `φ_mid^W ≫ fixedRepMap SC.g W = (fixedRepMap SA.g W ⊗ 𝟙 (Rep.quotientToInvariants B W)) ≫ φ''^W`.

Same route as `fixedTensorPairing_sq_left`: `tensorCoeff_naturality` +
`fixedRepMap_comp` + the ambient square. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (level-W right SES square hφ''^W)
theorem fixedTensorPairing_sq_right {SA SC : ShortComplex (Rep k G)} (B : Rep k G)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (W : Subgroup G) [W.Normal] :
    fixedTensorPairing SA.X₂ B SC.X₂ φ_mid W ≫ fixedRepMap SC.X₂ SC.X₃ SC.g W
      = MonoidalCategory.tensorHom (fixedRepMap SA.X₂ SA.X₃ SA.g W)
          (𝟙 (Rep.quotientToInvariants B W)) ≫
          fixedTensorPairing SA.X₃ B SC.X₃ φ'' W := by
  simp only [fixedTensorPairing]
  rw [Category.assoc, ← fixedRepMap_comp, hφ'', fixedRepMap_comp, ← Category.assoc,
    show (𝟙 (Rep.quotientToInvariants B W)) = fixedRepMap B B
        (𝟙 B) W from (fixedRepMap_id B W).symm,
    ← tensorCoeff_naturality, Category.assoc]

/-!
## Level-`W` chain-Leibniz core (assembly)

`profinite-cup-8-5-1-3` (sub-piece (A3) of `profinite-cup-8-5-1`, part (A) of the
`[C2 fix]` of `profinite-cup-8-5`; clause (iv), first-variable f.g. Tate branch of
`prop:profinite-cup-compat`).  This is the *assembly*: it plugs the concrete
deflation-thread connecting-representative cochain datum (A1) and the level-`W`
SES-valued pairing squares (A2) into the delta-LEFT chain heart
`groupCohomology.cochainCup_delta_left_heart` (A4, `profinite-cup-8-5-1-4`), producing the
finite-layer first-variable δ-Leibniz identity

    δ_pos( inf x_W ∪ y ) = ( δ_neg x_W ) ∪ y            (at level `W`)

in *framing (i)* — directly over the complete standard resolution at `H = G ⧸ W`
in **connecting-representative form**: the left side is the coboundary
`∂(a_lift ∪_{φ^W} b)` of the middle-level lift (whose δ_SC-connecting
representative is `δ_pos(inf x_W ∪ y)`), and the right side is
`(a_conn ∪_{φ'^W} b) ≫ fixedRepMap SC.f W`, the SC-connecting defining relation of
`(δ_neg x_W) ∪ y`, with `a_conn` the negative connecting representative of the
concrete deflation cochain `deflNegCochain SA.X₃ W N x` (`= x_W`).  The two
connecting-representative squares `hga`/`hfa` are exposed in the existential so
`a_lift`/`a_conn` are pinned to *the* connecting reps of the concrete
deflation-thread representative — not arbitrary cochains satisfying the heart
hypotheses.  Framing (i) is chosen (per the parent's session-1 note) because (B)
(`profinite-cup-8-5-2`) consumes the deflation-bridge output directly.

The negative degree is `p = Int.negSucc N = -1-N = i-1 ≤ -1` (with `i = -N ≤ 0`,
`N ≥ 1`) and the positive degree is `q = m ≥ 1`; the coboundary lands at
`(i-1)+m → i+m`, matching the sign/degree conventions of
`profiniteCup_compat_delta_fst_fg`.  All content is chain-level algebra already
proven upstream; this glue is a thin, machine-checked composition (no limits, no
colimits, no Leibniz re-derivation).
-/

section DeflLayerLeibniz

open groupCohomology TateCohomology ContinuousCohomology

-- The chain-Leibniz assembly is finite-group content over the complete standard
-- resolution at `H = G ⧸ W` (`[Finite G]`, `deflNegCochain`), but the A2 pairing
-- squares are consumed through `tensorCoeff_naturality`, which lives in a
-- profinite (topology) section of `Compat.lean`.  In the intended application (B)
-- the group `G` is a finite quotient `G₀ ⧸ W'` of the ambient profinite group,
-- which carries the discrete/compact/totally-disconnected topology, so requiring
-- these instances here is faithful to usage.
variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite G] [DecidableEq G]
  (SA SC : ShortComplex (Rep k G)) (B : Rep k G)
  (W : Subgroup G) [W.Normal] [DecidablePred (· ∈ W)] [Finite W]
  [DecidableEq (G ⧸ W)] [Finite (G ⧸ W)]

omit [DecidablePred (· ∈ W)] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
/-- **Level-`W` first-variable chain-Leibniz core** (`profinite-cup-8-5-1-3`,
sub-piece (A3) — the assembly).

For a short exact sequence `SA : 0 → SA.X₁ → SA.X₂ → SA.X₃ → 0` of discrete
`G`-modules whose level-`W` fixed-point sequence
`SA.map (quotientToInvariantsFunctor W)` is short exact (`hSAW`), a discrete
`G`-module `B`, an ambient middle pairing `φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂` with the
two SES-valued pairing squares against `φ' : SA.X₁ ⊗ B ⟶ SC.X₁` and
`φ'' : SA.X₃ ⊗ B ⟶ SC.X₃`, a complete-resolution cocycle value function `x` over
`SA.X₃` (the concrete deflation-thread representative), a diagonal approximation
`D` at `H = G ⧸ W`, and a level-`W` cocycle cochain `b` (representing `y`), there
exist the negative connecting representatives `a_lift`/`a_conn` of
`x_W = deflNegCochain SA.X₃ W N x` satisfying the two connecting-representative
squares and the finite-layer chain-Leibniz identity
`δ_pos(inf x_W ∪ y) = (δ_neg x_W) ∪ y` (in connecting-representative form).

Proof: obtain the `a`-datum from `exists_connecting_cochain_datum_deflFiberSum`
(A1) and feed it, together with the level-`W` pairing squares
`fixedTensorPairing_sq_left`/`_right` (A2), into `cochainCup_delta_left_heart`
(A4). -/
-- blueprint.tex prop:profinite-cup-compat (iv), first-variable f.g. Tate branch
-- blueprint.tex cup:delta (i) (finite-layer chain-Leibniz core, connecting-rep form)
theorem deflLayer_chainLeibniz_left
    (hSAW : (SA.map (Rep.quotientToInvariantsFunctor (k := k) W)).ShortExact)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (D : groupCohomology.DiagonalApprox k (G ⧸ W)) (N : ℕ) [NeZero N]
    (x : Rep.EquivariantValueFun SA.X₃ (Fin (N + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle SA.X₃ N x)
    (m : ℤ) (b : (completeStandardComplex k (G ⧸ W)).X m ⟶ Rep.quotientToInvariants B W)
    (hb : (completeStandardComplex k (G ⧸ W)).d (m + 1) m ≫ b = 0) :
    ∃ (a_lift : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc N)
        ⟶ Rep.quotientToInvariants SA.X₂ W)
      (a_conn : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc N + 1)
          ⟶ Rep.quotientToInvariants SA.X₁ W),
      -- (hga) `a_lift` lifts the concrete deflation-thread representative `x_W`
      a_lift ≫ fixedRepMap SA.X₂ SA.X₃ SA.g W
          = groupCohomology.deflNegCochain SA.X₃ W N x ≫ eqToHom rfl ∧
      -- (hfa) `a_conn` is the negative connecting representative
      a_conn ≫ fixedRepMap SA.X₁ SA.X₂ SA.f W
          = (completeStandardComplex k (G ⧸ W)).d (Int.negSucc N + 1) (Int.negSucc N) ≫ a_lift ∧
      -- the finite-layer chain-Leibniz identity `δ_pos(inf x_W ∪ y) = (δ_neg x_W) ∪ y`
      (completeStandardComplex k (G ⧸ W)).d (Int.negSucc N + m + 1) (Int.negSucc N + m) ≫
          groupCohomology.cochainCup D (fixedTensorPairing SA.X₂ B SC.X₂ φ_mid W)
            (Int.negSucc N) m a_lift b
        = eqToHom (by rw [show (Int.negSucc N + m + 1 : ℤ) = (Int.negSucc N + 1) + m by ring]) ≫
            (groupCohomology.cochainCup D (fixedTensorPairing SA.X₁ B SC.X₁ φ' W)
              (Int.negSucc N + 1) m a_conn b ≫ fixedRepMap SC.X₁ SC.X₂ SC.f W) := by
  obtain ⟨a_lift, a_conn, hga, hfa⟩ :=
    groupCohomology.exists_connecting_cochain_datum_deflFiberSum SA.X₃ W N x hSAW rfl hx
  refine ⟨a_lift, a_conn, hga, hfa, ?_⟩
  exact groupCohomology.cochainCup_delta_left_heart D
    (fixedRepMap SA.X₁ SA.X₂ SA.f W) (fixedRepMap SA.X₂ SA.X₃ SA.g W)
    (fixedRepMap SC.X₁ SC.X₂ SC.f W) (fixedRepMap SC.X₂ SC.X₃ SC.g W)
    (fixedTensorPairing SA.X₂ B SC.X₂ φ_mid W)
    (fixedTensorPairing SA.X₁ B SC.X₁ φ' W)
    (fixedTensorPairing SA.X₃ B SC.X₃ φ'' W)
    (fixedTensorPairing_sq_left B φ_mid φ' hφ' W)
    (fixedTensorPairing_sq_right B φ_mid φ'' hφ'' W)
    (Int.negSucc N) m a_lift a_conn
    (groupCohomology.deflNegCochain SA.X₃ W N x ≫ eqToHom rfl) b hga hfa hb

end DeflLayerLeibniz

end ContinuousCohomology
