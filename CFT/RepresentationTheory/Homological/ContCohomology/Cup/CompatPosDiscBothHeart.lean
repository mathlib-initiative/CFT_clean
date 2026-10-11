/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatLeibnizCore


/-!
# Level-`W` two-sided chain δ-Leibniz heart for the positive-discrete dual route

Route-(1) child **B-cochain** of `dual-5-2-2-4-3-compat-lc-3-3-1` (blueprint
`prop:profinite-cup-compat` (v'-β) proof body, blueprint.tex L6380–L6500), the
chain-level Leibniz heart at the common layer `W`.

This file is the two-sided (`cup:delta-both`(a) / `cup:tate`) analog of the
first-variable delta-LEFT assembly `deflLayer_chainLeibniz_left`
(`CFT/ProfiniteCup/CompatLeibnizCore.lean`).  In the delta-both shape the three
evaluation pairings land in a *single* target object `C` (not an SES), and both
factors are connecting representatives:

* the **first (positive) factor** — the class `ahat ∈ tateProfinite S.X₃ m`,
  `1 ≤ m`, of the discrete short exact dual sequence `S` — is supplied through its
  level-`W` continuous-cochain connecting-representative datum
  `a_lift`/`a_conn`/`a''` (the bundle produced by child B-repr; taken here as
  explicit hypotheses so this heart is decoupled from the extraction);
* the **second (negative) factor** — the class `α ∈ tateProfinite T.X₃ (q-1)`,
  `q - 1 ≤ 0`, of the original short exact sequence `T` — is produced here from the
  deflation-thread cocycle value function `y` via
  `groupCohomology.exists_connecting_cochain_datum_deflFiberSum`, exactly as in
  `deflLayer_chainLeibniz_left`.

The heart engine is `groupCohomology.cochainCup_delta_both_heart` (`CFT/Cup/Cochain.lean`),
fed with the level-`W` restricted pairings `fixedTensorPairing` and the two
level-`W` both-heart compatibility squares proved here
(`fixedTensorPairing_sq_both_left`/`_right`).  The `hann` annihilation square is
*not* consumed here — it kills the middle-lift contribution only once the identity
is evaluated by the pairing in the descent child (B-descend); the output shape here
is exactly the signed two-term `= ∂(middle cup)` identity that B-descend consumes.

## Reuse

No new Leibniz/cup/limit machinery is introduced.  Everything is a thin,
machine-checked composition of `cochainCup_delta_both_heart`, `fixedTensorPairing`,
`tensorCoeff_naturality`, `fixedRepMap_comp`/`_id`, and
`exists_connecting_cochain_datum_deflFiberSum` / `deflNegCochain`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationFiberSum.lean`).
noncomputable local instance instFintypeOfFiniteCPDBH (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open TateCohomology ContinuousCohomology groupCohomology

universe u

section BothHeartSquares

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Level-`W` both-heart LEFT compatibility square** (`profinite-cup-8-5-1`
level-`W` two-sided analog of `fixedTensorPairing_sq_left`).

From the ambient (discrete-module) single-target square
`hleft : (𝟙 S.X₂ ⊗ T.f) ≫ φ = (S.g ⊗ 𝟙 T.X₁) ≫ φ_left` between the middle
evaluation pairing `φ : S.X₂ ⊗ T.X₂ ⟶ C` and the left pairing datum
`φ_left : S.X₃ ⊗ T.X₁ ⟶ C`, the level-`W` restriction consumed by
`groupCohomology.cochainCup_delta_both_heart` holds:

  `(𝟙 (Rep.quotientToInvariants S.X₂ W) ⊗ fixedRepMap T.f W) ≫ φ^W`
    `= (fixedRepMap S.g W ⊗ 𝟙 (Rep.quotientToInvariants T.X₁ W)) ≫ φ_left^W`.

Pure monoidal/`tensorHom` naturality (`tensorCoeff_naturality` + `fixedRepMap_comp`
+ the ambient square), mirroring the inline `hleft_fin` step of the whole-module
`profiniteCup_delta_both_pos_neg` (`Compat.lean`). -/
-- blueprint.tex cup:delta-both (a) / cup:tate: level-W left square hleft^W
theorem fixedTensorPairing_sq_both_left
    (S T : ShortComplex (Rep k G)) (C : Rep k G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ
        = MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (W : Subgroup G) [W.Normal] :
    MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₂ W))
        (fixedRepMap T.X₁ T.X₂ T.f W) ≫
        fixedTensorPairing S.X₂ T.X₂ C φ W
      = MonoidalCategory.tensorHom (fixedRepMap S.X₂ S.X₃ S.g W)
          (𝟙 (Rep.quotientToInvariants T.X₁ W)) ≫
        fixedTensorPairing S.X₃ T.X₁ C φ_left W := by
  simp only [fixedTensorPairing]
  rw [show (𝟙 (Rep.quotientToInvariants S.X₂ W)) = fixedRepMap S.X₂ S.X₂ (𝟙 S.X₂) W
      from (fixedRepMap_id _ _).symm,
    ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hleft,
    show (𝟙 (Rep.quotientToInvariants T.X₁ W)) = fixedRepMap T.X₁ T.X₁ (𝟙 T.X₁) W
      from (fixedRepMap_id _ _).symm,
    fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Level-`W` both-heart RIGHT compatibility square** (`profinite-cup-8-5-1`
level-`W` two-sided analog of `fixedTensorPairing_sq_right`).

From the ambient single-target square
`hright : (S.f ⊗ 𝟙 T.X₂) ≫ φ = (𝟙 S.X₁ ⊗ T.g) ≫ φ_right` between the middle
pairing `φ : S.X₂ ⊗ T.X₂ ⟶ C` and the right pairing datum
`φ_right : S.X₁ ⊗ T.X₃ ⟶ C`, the level-`W` square consumed by
`groupCohomology.cochainCup_delta_both_heart` holds:

  `(fixedRepMap S.f W ⊗ 𝟙 (Rep.quotientToInvariants T.X₂ W)) ≫ φ^W`
    `= (𝟙 (Rep.quotientToInvariants S.X₁ W) ⊗ fixedRepMap T.g W) ≫ φ_right^W`.

Same route as `fixedTensorPairing_sq_both_left`, mirroring `hright_fin` of
`profiniteCup_delta_both_pos_neg`. -/
-- blueprint.tex cup:delta-both (a) / cup:tate: level-W right square hright^W
theorem fixedTensorPairing_sq_both_right
    (S T : ShortComplex (Rep k G)) (C : Rep k G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ
        = MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (W : Subgroup G) [W.Normal] :
    MonoidalCategory.tensorHom (fixedRepMap S.X₁ S.X₂ S.f W)
        (𝟙 (Rep.quotientToInvariants T.X₂ W)) ≫
        fixedTensorPairing S.X₂ T.X₂ C φ W
      = MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₁ W))
          (fixedRepMap T.X₂ T.X₃ T.g W) ≫
        fixedTensorPairing S.X₁ T.X₃ C φ_right W := by
  simp only [fixedTensorPairing]
  rw [show (𝟙 (Rep.quotientToInvariants T.X₂ W)) = fixedRepMap T.X₂ T.X₂ (𝟙 T.X₂) W
      from (fixedRepMap_id _ _).symm,
    ← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp, hright,
    show (𝟙 (Rep.quotientToInvariants S.X₁ W)) = fixedRepMap S.X₁ S.X₁ (𝟙 S.X₁) W
      from (fixedRepMap_id _ _).symm,
    fixedRepMap_comp, ← Category.assoc, ← tensorCoeff_naturality, Category.assoc]

end BothHeartSquares

section DeflLayerBoth

open groupCohomology TateCohomology ContinuousCohomology

-- As in `deflLayer_chainLeibniz_left`, the assembly is finite-group content over
-- the complete standard resolution at `H = G ⧸ W`, while the level-`W` pairing
-- squares are consumed through `tensorCoeff_naturality` (a profinite/topology
-- section).  In the intended application `G` is a finite quotient of the ambient
-- profinite group, which carries these instances.
variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite G] [DecidableEq G]
  (S T : ShortComplex (Rep k G)) (C : Rep k G)
  (W : Subgroup G) [W.Normal] [DecidablePred (· ∈ W)] [Finite W]
  [DecidableEq (G ⧸ W)] [Finite (G ⧸ W)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [DecidablePred (· ∈ W)] in
/-- **Level-`W` two-sided chain δ-Leibniz heart** (route-(1) child B-cochain;
blueprint `cup:delta-both`(a) / `cup:tate`, `prop:profinite-cup-compat` (v'-β)
proof body).

Given
* the ambient evaluation pairings `φ : S.X₂ ⊗ T.X₂ ⟶ C`,
  `φ_left : S.X₃ ⊗ T.X₁ ⟶ C`, `φ_right : S.X₁ ⊗ T.X₃ ⟶ C` with the two
  compatibility squares `hleft`/`hright`,
* the **positive-factor** connecting-representative cochain datum of `ahat` at
  level `W` — `a_lift`/`a_conn`/`a''` at degree `m` with the two connecting
  squares `hga`/`hfa` (the child B-repr continuous-cochain bundle `z''`/`z`/`x`
  transported to level-`W` cochains),
* a diagonal approximation `D` at `H = G ⧸ W`, and
* the **negative-factor** deflation-thread cocycle value function `y` over `T.X₃`
  (`hy`), whose level-`W` fixed-point sequence of `T` is short exact (`hTW`),

there exist the negative connecting representatives `b_lift`/`b_conn` of the
concrete deflation cochain `deflNegCochain T.X₃ W N y` (at degree
`q' = Int.negSucc N`) satisfying the two connecting squares, and the signed
two-term `= coboundary` chain identity

    (eqToHom … ≫ cochainCup D φ_right^W (m+1) q' a_conn (deflNegCochain …))
      + (Int.negOnePow m) • (eqToHom … ≫ cochainCup D φ_left^W m (q'+1) a'' b_conn)
      = ∂ (cochainCup D φ^W m q' a_lift b_lift)

over the complete standard resolution at `H = G ⧸ W`, where the level-`W`
restricted pairings are `φ^W := fixedTensorPairing S.X₂ T.X₂ C φ W`,
`φ_left^W := fixedTensorPairing S.X₃ T.X₁ C φ_left W`,
`φ_right^W := fixedTensorPairing S.X₁ T.X₃ C φ_right W`.

Proof: obtain the negative deflation datum from
`exists_connecting_cochain_datum_deflFiberSum` and feed it, together with the
supplied positive datum and the level-`W` squares
`fixedTensorPairing_sq_both_left`/`_right`, into `cochainCup_delta_both_heart`.
This is a thin, machine-checked composition (no limits, no colimits, no Leibniz
re-derivation). -/
-- blueprint.tex cup:delta-both (a) / cup:tate (level-W two-sided chain heart, connecting-rep form)
theorem deflLayer_chainLeibniz_both
    (hTW : (T.map (Rep.quotientToInvariantsFunctor (k := k) W)).ShortExact)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ
        = MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ
        = MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (D : groupCohomology.DiagonalApprox k (G ⧸ W)) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun T.X₃ (Fin (N + 1) → G))
    (hy : TateCohomology.IsCompleteResolutionCocycle T.X₃ N y)
    (m : ℤ)
    (a_lift : (completeStandardComplex k (G ⧸ W)).X m ⟶ Rep.quotientToInvariants S.X₂ W)
    (a_conn : (completeStandardComplex k (G ⧸ W)).X (m + 1) ⟶ Rep.quotientToInvariants S.X₁ W)
    (a'' : (completeStandardComplex k (G ⧸ W)).X m ⟶ Rep.quotientToInvariants S.X₃ W)
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g W = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f W
        = (completeStandardComplex k (G ⧸ W)).d (m + 1) m ≫ a_lift) :
    ∃ (b_lift : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc N) ⟶
        Rep.quotientToInvariants T.X₂ W)
      (b_conn : (completeStandardComplex k (G ⧸ W)).X (Int.negSucc N + 1) ⟶
        Rep.quotientToInvariants T.X₁ W),
      -- (hgb) `b_lift` lifts the concrete deflation-thread representative
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g W
          = groupCohomology.deflNegCochain T.X₃ W N y ≫ eqToHom rfl ∧
      -- (hfb) `b_conn` is the negative connecting representative
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f W
          = (completeStandardComplex k (G ⧸ W)).d (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift ∧
      -- the level-`W` signed two-term `= coboundary` chain identity
      (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = (m + 1) + Int.negSucc N by ring]) ≫
          groupCohomology.cochainCup D (fixedTensorPairing S.X₁ T.X₃ C φ_right W)
            (m + 1) (Int.negSucc N) a_conn
              (groupCohomology.deflNegCochain T.X₃ W N y ≫ eqToHom rfl))
        + (Int.negOnePow m : ℤ) •
          (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = m + (Int.negSucc N + 1) by ring]) ≫
            groupCohomology.cochainCup D (fixedTensorPairing S.X₃ T.X₁ C φ_left W)
              m (Int.negSucc N + 1) a'' b_conn)
        = (completeStandardComplex k (G ⧸ W)).d (m + Int.negSucc N + 1) (m + Int.negSucc N) ≫
            groupCohomology.cochainCup D (fixedTensorPairing S.X₂ T.X₂ C φ W)
              m (Int.negSucc N) a_lift b_lift := by
  obtain ⟨b_lift, b_conn, hgb, hfb⟩ :=
    groupCohomology.exists_connecting_cochain_datum_deflFiberSum T.X₃ W N y hTW rfl hy
  refine ⟨b_lift, b_conn, hgb, hfb, ?_⟩
  exact groupCohomology.cochainCup_delta_both_heart D
    (fixedRepMap S.X₁ S.X₂ S.f W) (fixedRepMap S.X₂ S.X₃ S.g W)
    (fixedRepMap T.X₁ T.X₂ T.f W) (fixedRepMap T.X₂ T.X₃ T.g W)
    (fixedTensorPairing S.X₂ T.X₂ C φ W)
    (fixedTensorPairing S.X₃ T.X₁ C φ_left W)
    (fixedTensorPairing S.X₁ T.X₃ C φ_right W)
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft W)
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright W)
    m (Int.negSucc N) a_lift a_conn a''
    b_lift b_conn (groupCohomology.deflNegCochain T.X₃ W N y ≫ eqToHom rfl)
    hga hfa hgb hfb

end DeflLayerBoth

end ContinuousCohomology
