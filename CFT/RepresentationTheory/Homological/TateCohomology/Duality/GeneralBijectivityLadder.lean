/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESFiveLemmaPackage

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDeltaRung

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ProfiniteAssembly

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual


/-!
# Budget-safe ladder maps for the general `i ≤ 0` bijectivity (`dual-4-4-ladder-defs`)

Task `dual-4-4-ladder-defs`.  The `dual-4-4` five-lemma assembly of
`thetaLeZeroCts_bijective` (`CFT/Duality/GeneralBijectivityNonpos.lean`) type-checks
*logically* as a single monolithic proof term, but exceeds the binding elaboration
budget: with all 13 ladder maps `let`-bound locally the map + `FiveLemmaLadder`-type
unification through `groupCohomology.dualSC SA C` / `homRep` / `tateProfinite` /
`Additive (homRepProfiniteGrp …)` times out even at `maxHeartbeats 800000`
(RUN 6 negative result, recorded in `dual-4-4` notes).

Per `ELABORATION.md` / the elaboration-budget policy the fix is **extraction**: the
ladder pieces are defined here as *top-level* declarations, each of which
elaborates in isolation well under budget, so the final assembly references them by
**name** and never `whnf`-unfolds the map/ladder-type stack in one shot.

## The ladder

Blueprint `dual:abstract`(i) Step 2 runs the compact-abelian five lemma on

```
 Θ^{i-1}(F̃) ─f₁→ Θ^{i-1}(R̃) ─f₂→ Θ^i(Ã) ─f₃→ Θ^i(F̃) ─f₄→ Θ^i(R̃)     (upper)
   │θ₁            │θ₂            │θ₃           │θ₄           │θ₅
 D(F,3-i) ─g₁→ D(R,3-i) ─g₂→ D(A,2-i) ─g₃→ D(F,2-i) ─g₄→ D(R,2-i)     (lower)
```

where `F̃ = Hom(F,C) = (dualSC SA C).X₂`, `R̃ = Hom(R,C) = (dualSC SA C).X₃`,
`Ã = Hom(A,C) = (dualSC SA C).X₁`, `D(M,j) = (TateDisc M j →ₜ+ ℚ/ℤ)`, and
`0 → R → F → A → 0` is the `ℤ`-free presentation of `A`.

* The **upper maps** `f₁ … f₄` are the same-degree/connecting maps of the
  level-compact Tate LES of `groupCohomology.dualSC SA C`, exposed generically over any
  `LevelCompactSES` (`ladderMapF1`/`F2`/`F3`/`F4`); the `dual-4-4` assembly
  instantiates the bundle `S := hSES` built in `GeneralBijectivityNonpos`.
* The **lower maps** `g₁ … g₄` are the `ℚ/ℤ`-duals (`tateDual`) of the A-side
  ordinary positive-degree Tate LES of `0 → R → F → A → 0`
  (`ladderMapGrho`/`Gpi` for the two functoriality rungs, `ladderMapG2` for the
  connecting rung, which absorbs the blueprint sign `(-1)^{|i-1|+1}` of
  `thetaDeltaLadderRung`).
* The **verticals** `θ₁ … θ₅` are the continuous adjoint pairing maps
  `thetaLeZeroCtsHom`, read through the source incarnation `eSrc`, exposed as
  `ladderTheta{A,F,R}` over a `ThetaResolutionVerticals` bundle; the `dual-4-4`
  assembly uses `Vim1` (degree `i-1`) for `θ₁ = ladderThetaF Vim1`,
  `θ₂ = ladderThetaR Vim1` and `Vi` (degree `i`) for `θ₃ = ladderThetaA Vi`,
  `θ₄ = ladderThetaF Vi`, `θ₅ = ladderThetaR Vi`.
* The **four corner bijectivity** facts are `ladderThetaF_bijective` /
  `ladderThetaR_bijective` (re-exporting the `ℤ`-free corner iso
  `thetaLeZeroCts_bijective_free`, `dual-4-3-1`), consumed at `Vim1`
  (`θ₁`, `θ₂`) and `Vi` (`θ₄`, `θ₅`).

The sibling tasks `dual-4-4-rows` / `dual-4-4-squares` prove the six exact-row and
four commuting-square `FiveLemmaLadder` fields about these named maps, and
`dual-4-4` assembles `FiveLemmaLadder` and reads off `middle_bijective`.  Every map
here is faithful to the blueprint (no hypothesis added/dropped/weakened); the
declarations are deliberately *generic* so each elaborates cheaply and the assembly
carries only the (unavoidable) `FiveLemmaLadder`-field defeq.
-/

@[expose] public section

open CategoryTheory
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Upper maps (level-compact Tate LES of the dual sequence) -/

section Upper

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃)

/-- **Ladder upper map `f₁`** (`dual:abstract`(i) Step 2): the same-degree map
`Θ^{i-1}(B₂) → Θ^{i-1}(B₃)` of the level-compact Tate LES, `= S.mapj (i-1)`. -/
-- blueprint.tex dual:abstract (i) Step 2 (upper map f₁ = mapj (i-1))
@[implicit_reducible]
noncomputable def ladderMapF1 (i : ℤ) :
    ↥(tateProfinite B₂ (i - 1)) →+ ↥(tateProfinite B₃ (i - 1)) :=
  (S.mapj (i - 1)).hom.toAddMonoidHom

/-- **Ladder upper map `f₂`** (`dual:abstract`(i) Step 2): the connecting map
`Θ^{i-1}(B₃) → Θ^i(B₁)` of the level-compact Tate LES, `= S.delta (i-1)`
recast along `(i-1)+1 = i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (upper map f₂ = δ^{i-1} recast to degree i)
noncomputable def ladderMapF2 (i : ℤ) (hi : i ≤ 0) :
    ↥(tateProfinite B₃ (i - 1)) →+ ↥(tateProfinite B₁ i) :=
  ((S.delta (i - 1) (by omega)) ≫
    eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom

/-- Evaluation of `ladderMapF2`: the connecting map followed by the degree recast. -/
theorem ladderMapF2_apply (i : ℤ) (hi : i ≤ 0) (x : ↥(tateProfinite B₃ (i - 1))) :
    ladderMapF2 S i hi x
      = (eqToHom (show tateProfinite B₁ ((i - 1) + 1) = tateProfinite B₁ i from by
          rw [show (i - 1) + 1 = i from by ring])).hom ((S.delta (i - 1) (by omega)).hom x) :=
  rfl

/-- **Ladder upper map `f₃`** (`dual:abstract`(i) Step 2): the same-degree map
`Θ^i(B₁) → Θ^i(B₂)` of the level-compact Tate LES, `= S.mapι i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (upper map f₃ = mapι i)
@[implicit_reducible]
noncomputable def ladderMapF3 (i : ℤ) :
    ↥(tateProfinite B₁ i) →+ ↥(tateProfinite B₂ i) :=
  (S.mapι i).hom.toAddMonoidHom

/-- **Ladder upper map `f₄`** (`dual:abstract`(i) Step 2): the same-degree map
`Θ^i(B₂) → Θ^i(B₃)` of the level-compact Tate LES, `= S.mapj i`. -/
-- blueprint.tex dual:abstract (i) Step 2 (upper map f₄ = mapj i)
@[implicit_reducible]
noncomputable def ladderMapF4 (i : ℤ) :
    ↥(tateProfinite B₂ i) →+ ↥(tateProfinite B₃ i) :=
  (S.mapj i).hom.toAddMonoidHom

end Upper

/-! ## Lower maps (`ℚ/ℤ`-dual of the A-side positive Tate LES) -/

section Lower

/-- **Ladder lower functoriality map along `ρ`** (`dual:abstract`(i) Step 2): the
`ℚ/ℤ`-dual `D(F,n) → D(R,n)` of the A-side row map `ρ_* = tateProfiniteMap R F ρ n`.
Instantiated as `g₄ = ladderMapGrho ρ (2-i)` and `g₁ = ladderMapGrho ρ (2-(i-1))`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower map = tateDual ρ_*)
noncomputable def ladderMapGrho {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ) :
    (TateDisc F n →ₜ+ QModZd) →+ (TateDisc R n →ₜ+ QModZd) :=
  tateDual (M := R) (M' := F) (j := n) (j' := n) (tateProfiniteMap R F ρ n).hom.toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- Evaluation of `ladderMapGrho`: it is `tateDual` of `ρ_*`. -/
theorem ladderMapGrho_apply {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ)
    (φ : TateDisc F n →ₜ+ QModZd) :
    ladderMapGrho ρ n φ
      = tateDual (M := R) (M' := F) (j := n) (j' := n)
          (tateProfiniteMap R F ρ n).hom.toAddMonoidHom φ :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- `ladderMapGrho` as a map: it is `tateDual` of `ρ_*`. -/
theorem ladderMapGrho_def {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ) :
    ladderMapGrho ρ n
      = tateDual (M := R) (M' := F) (j := n) (j' := n)
          (tateProfiniteMap R F ρ n).hom.toAddMonoidHom :=
  rfl

/-- **Ladder lower functoriality map along `π`** (`dual:abstract`(i) Step 2): the
`ℚ/ℤ`-dual `D(A,n) → D(F,n)` of the A-side row map `π_* = tateProfiniteMap F A π n`.
Instantiated as `g₃ = ladderMapGpi π (2-i)`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower map = tateDual π_*)
noncomputable def ladderMapGpi {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ) :
    (TateDisc A n →ₜ+ QModZd) →+ (TateDisc F n →ₜ+ QModZd) :=
  tateDual (M := F) (M' := A) (j := n) (j' := n) (tateProfiniteMap F A π n).hom.toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- Evaluation of `ladderMapGpi`: it is `tateDual` of `π_*`. -/
theorem ladderMapGpi_apply {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ)
    (φ : TateDisc A n →ₜ+ QModZd) :
    ladderMapGpi π n φ
      = tateDual (M := F) (M' := A) (j := n) (j' := n)
          (tateProfiniteMap F A π n).hom.toAddMonoidHom φ :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- `ladderMapGpi` as a map: it is `tateDual` of `π_*`. -/
theorem ladderMapGpi_def {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ) :
    ladderMapGpi π n
      = tateDual (M := F) (M' := A) (j := n) (j' := n)
          (tateProfiniteMap F A π n).hom.toAddMonoidHom :=
  rfl

/-- **Ladder lower connecting map `g₂`** (`dual:abstract`(i) Step 2): the
`ℚ/ℤ`-dual `D(R,2-(i-1)) → D(A,2-i)` of the A-side connecting map
`δ_A = tateProfiniteδPosDisc … (2-i)` recast along `(2-i)+1 = 2-(i-1)`, scaled by
the blueprint sign `(-1)^{|i-1|+1}` (absorbed here so the δ-rung square
`thetaDeltaLadderRung` at `m = i-1` reads as `g₂ ∘ θ₂ = θ₃ ∘ f₂`).  `S.X₁ = R`,
`S.X₃ = A`. -/
-- blueprint.tex dual:abstract (i) Step 2 (lower connecting map g₂ = (-1)^{|i-1|+1} • tateDual δ_A)
-- blueprint.tex prop:profinite-cup-compat (v'-α) sign
noncomputable def ladderMapG2 (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (i : ℤ) (hi : i ≤ 0) :
    (TateDisc S.X₁ (2 - (i - 1)) →ₜ+ QModZd) →+ (TateDisc S.X₃ (2 - i) →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) •
    tateDual (M := S.X₃) (M' := S.X₁) (j := 2 - i) (j' := 2 - (i - 1))
      ((tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
        eqToHom (show tateProfinite S.X₁ ((2 - i) + 1) = tateProfinite S.X₁ (2 - (i - 1))
          from by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom)

/-- `ladderMapG2` unfolded: the signed `tateDual` of the recast connecting map. -/
theorem ladderMapG2_def (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (i : ℤ) (hi : i ≤ 0) :
    ladderMapG2 S hSE hd₁ hd₂ hd₃ i hi
      = ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) •
        tateDual (M := S.X₃) (M' := S.X₁) (j := 2 - i) (j' := 2 - (i - 1))
          ((tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
            eqToHom (show tateProfinite S.X₁ ((2 - i) + 1) = tateProfinite S.X₁ (2 - (i - 1))
              from by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom) :=
  rfl

end Lower

/-! ## Vertical maps and the four corner bijectivity facts -/

section Verticals

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticals C fmC hCd i hi A F R)

/-- **Middle vertical `θ₃ = θ(A)`** as an `AddMonoidHom`
`Θ^i(Hom(A,C)) → D(A,2-i)` (`dual:abstract`(i) Step 2): the continuous adjoint
pairing map `thetaLeZeroCtsHom` of the A-corner, read through the incarnation
`eSrcA` (the statement's `hlc`/`eSrc`). -/
-- blueprint.tex dual:abstract (i) Step 2 (middle vertical θ(A) as AddMonoidHom)
noncomputable def ladderThetaA :
    ↥(tateProfinite (homRep A C) i) →+ (TateDisc A (2 - i) →ₜ+ QModZd) :=
  (thetaLeZeroCtsHom A C fmC hCd i hi V.hlcA V.eSrcA).comp V.eSrcA.symm.toAddMonoidHom

/-- **Outer vertical `θ(F)`** as an `AddMonoidHom` `Θ^i(Hom(F,C)) → D(F,2-i)`
(`dual:abstract`(i) Step 2, `ℤ`-free corner): the continuous adjoint pairing map of
the F-corner, read through the incarnation `eSrcF`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(F) as AddMonoidHom)
noncomputable def ladderThetaF :
    ↥(tateProfinite (homRep F C) i) →+ (TateDisc F (2 - i) →ₜ+ QModZd) :=
  (thetaLeZeroCtsHom F C fmC hCd i hi V.hlcF V.eSrcF).comp V.eSrcF.symm.toAddMonoidHom

/-- **Outer vertical `θ(R)`** as an `AddMonoidHom` `Θ^i(Hom(R,C)) → D(R,2-i)`
(`dual:abstract`(i) Step 2, `ℤ`-free corner): the continuous adjoint pairing map of
the R-corner, read through the incarnation `eSrcR`. -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(R) as AddMonoidHom)
noncomputable def ladderThetaR :
    ↥(tateProfinite (homRep R C) i) →+ (TateDisc R (2 - i) →ₜ+ QModZd) :=
  (thetaLeZeroCtsHom R C fmC hCd i hi V.hlcR V.eSrcR).comp V.eSrcR.symm.toAddMonoidHom

/-- Evaluation of `ladderThetaA`: `θ(A)` read through `eSrcA.symm`. -/
theorem ladderThetaA_apply (x : ↥(tateProfinite (homRep A C) i)) :
    ladderThetaA V x = thetaLeZeroCts A C fmC hCd i hi V.hlcA V.eSrcA (V.eSrcA.symm x) :=
  rfl

/-- Evaluation of `ladderThetaF`: `θ(F)` read through `eSrcF.symm`. -/
theorem ladderThetaF_apply (x : ↥(tateProfinite (homRep F C) i)) :
    ladderThetaF V x = thetaLeZeroCts F C fmC hCd i hi V.hlcF V.eSrcF (V.eSrcF.symm x) :=
  rfl

/-- Evaluation of `ladderThetaR`: `θ(R)` read through `eSrcR.symm`. -/
theorem ladderThetaR_apply (x : ↥(tateProfinite (homRep R C) i)) :
    ladderThetaR V x = thetaLeZeroCts R C fmC hCd i hi V.hlcR V.eSrcR (V.eSrcR.symm x) :=
  rfl

/-- **`θ(F)` is a bijection** (`ℤ`-free corner, `dual-4-3-1`): the `AddMonoidHom`
`ladderThetaF` composes the corner iso `thetaLeZeroCts_bijective_free` with the
incarnation equivalence `eSrcF.symm`.  Used for `θ₁` (`Vim1`) and `θ₄` (`Vi`). -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(F) bijective)
theorem ladderThetaF_bijective : Function.Bijective (ladderThetaF V) := by
  have h : (ladderThetaF V : _ → _) = V.thetaF ∘ V.eSrcF.symm := by
    funext x; exact ladderThetaF_apply V x
  rw [h]
  exact V.thetaF_bijective.comp V.eSrcF.symm.bijective

/-- **`θ(R)` is a bijection** (`ℤ`-free corner, `dual-4-3-1`): the `AddMonoidHom`
`ladderThetaR` composes the corner iso `thetaLeZeroCts_bijective_free` with the
incarnation equivalence `eSrcR.symm`.  Used for `θ₂` (`Vim1`) and `θ₅` (`Vi`). -/
-- blueprint.tex dual:abstract (i) Step 2 (outer vertical θ(R) bijective)
theorem ladderThetaR_bijective : Function.Bijective (ladderThetaR V) := by
  have h : (ladderThetaR V : _ → _) = V.thetaR ∘ V.eSrcR.symm := by
    funext x; exact ladderThetaR_apply V x
  rw [h]
  exact V.thetaR_bijective.comp V.eSrcR.symm.bijective

end Verticals

/-! ## The four commuting squares of the five-lemma ladder

Task `dual-4-4-squares`.  The four `FiveLemmaLadder.sq*` fields, phrased as
top-level lemmas about the extracted ladder maps so the `dual-4-4` assembly cites
them by **name** (budget).  Each square is `∀ x, g_k (θ_k x) = θ_{k+1} (f_k x)`.

* `ladderSquareJ` is the `j`-rung functoriality square; the assembly instantiates
  it at `Vim1` (degree `i-1`) for `sq₁` (note `ladderMapF1 S i = ladderMapF4 S (i-1)`
  definitionally) and at `Vi` (degree `i`) for `sq₄`.
* `ladderSquareIota` is the `ι`-rung functoriality square, instantiated at `Vi`
  for `sq₃`.
* The `δ`-rung square `sq₂` is deferred to `dual-4-4-squares-1` (the connecting
  rung with the `(v'-α)` sign absorption + `eqToHom` degree reconciliation and the
  `IsLevelCompact`-DATA matching between `S.delta` and `thetaDeltaLadderRung`'s
  `δ̂`; see that task's description).

Both proofs feed the canonical eval-cup witnesses (`exists_evalCup_ladderColumn`)
to `thetaFunctorialitySquare_j`/`_iota` and convert to the ladder (tate-object)
form by substituting `x := eSrc*.symm u` (`AddEquiv.apply_symm_apply`).  The upper
maps `ladderMapF3`/`F4` coincide with the functoriality-square maps because
`(dualSC SA C).f/.g = (pre SA.g/f).app C` (hence the `hSi`/`hSj` hypotheses hold by
`rfl` in the assembly) and `S.mapι/mapj = tateProfiniteMap` by defeq. -/

section Squares

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticals C fmC hCd i hi A F R)

open MonoidalCategory in
/-- **`j`-rung functoriality square** (`dual:abstract`(i) Step 2 /
`prop:profinite-cup-compat`(ii)): `g₄ (θ₄ u) = θ₅ (f₄ u)` for the extracted maps,
with `f₄ = ladderMapF4 S i` (`= S.mapj i = tateProfiniteMap ((pre ρ).app C) i` once
`hSj : S.j = (pre ρ).app C`), `θ₄ = ladderThetaF V`, `θ₅ = ladderThetaR V`, and
`g₄ = ladderMapGrho V.ρ (2-i)`.  The assembly uses this at `Vi` (for `sq₄`) and at
`Vim1` (for `sq₁`, where `ladderMapF4 S (i-1) = ladderMapF1 S i` definitionally).
Reduces to `ThetaResolutionVerticals.thetaFunctorialitySquare_j` after
`x := V.eSrcF.symm u`. -/
-- blueprint.tex dual:abstract (i) Step 2 (j-rung square sq₁/sq₄; prop:profinite-cup-compat)
theorem ladderSquareJ
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥(tateProfinite (homRep F C) i)) :
    ladderMapGrho V.ρ (2 - i) (ladderThetaF V u)
      = ladderThetaR V (ladderMapF4 S i u) := by
  obtain ⟨cupF, hcupF⟩ := exists_evalCup_ladderColumn F C i hi
  obtain ⟨cupR, hcupR⟩ := exists_evalCup_ladderColumn R C i hi
  have hsq := congrFun (V.thetaFunctorialitySquare_j cupF cupR hcupF hcupR)
    (V.eSrcF.symm u)
  rw [AddEquiv.apply_symm_apply] at hsq
  have hf4 : ladderMapF4 S i u
      = (tateProfiniteMap (homRep F C) (homRep R C)
          ((MonoidalClosed.pre V.ρ).app C) i).hom u := by
    rw [ladderMapF4, LevelCompactSES.mapj, tateLESMapj, hSj]
    rfl
  rw [ladderMapGrho_apply, ladderThetaF_apply, ladderThetaR_apply, hf4]
  exact hsq.symm

open MonoidalCategory in
/-- **`ι`-rung functoriality square** (`dual:abstract`(i) Step 2 /
`prop:profinite-cup-compat`(ii)): `g₃ (θ₃ u) = θ₄ (f₃ u)` for the extracted maps,
with `f₃ = ladderMapF3 S i` (`= S.mapι i = tateProfiniteMap ((pre π).app C) i` once
`hSi : S.i = (pre π).app C`), `θ₃ = ladderThetaA V`, `θ₄ = ladderThetaF V`, and
`g₃ = ladderMapGpi V.π (2-i)`.  The assembly uses this at `Vi` (for `sq₃`).
Reduces to `ThetaResolutionVerticals.thetaFunctorialitySquare_iota` after
`x := V.eSrcA.symm u`. -/
-- blueprint.tex dual:abstract (i) Step 2 (ι-rung square sq₃; prop:profinite-cup-compat)
theorem ladderSquareIota
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSi : S.i = (MonoidalClosed.pre V.π).app C)
    (u : ↥(tateProfinite (homRep A C) i)) :
    ladderMapGpi V.π (2 - i) (ladderThetaA V u)
      = ladderThetaF V (ladderMapF3 S i u) := by
  obtain ⟨cupA, hcupA⟩ := exists_evalCup_ladderColumn A C i hi
  obtain ⟨cupF, hcupF⟩ := exists_evalCup_ladderColumn F C i hi
  have hsq := congrFun (V.thetaFunctorialitySquare_iota cupA cupF hcupA hcupF)
    (V.eSrcA.symm u)
  rw [AddEquiv.apply_symm_apply] at hsq
  have hf3 : ladderMapF3 S i u
      = (tateProfiniteMap (homRep A C) (homRep F C)
          ((MonoidalClosed.pre V.π).app C) i).hom u := by
    rw [ladderMapF3, LevelCompactSES.mapι, tateLESMapι, hSi]
    rfl
  rw [ladderMapGpi_apply, ladderThetaA_apply, ladderThetaF_apply, hf3]
  exact hsq.symm

end Squares

/-! ## The δ-rung degree-transport bridge (`dual-4-4-squares-1-1`)

The connecting-rung square `sq₂` (`dual-4-4-squares-1`) has, after the R-side
identification and the sign algebra, a single genuine obstruction: reconciling the
middle vertical `θ(A)` as `ClassFieldTheory.thetaDeltaLadderRung` produces it
(at degree `(i-1)+1`, with its own source incarnation `eSrcA'` and
`α : TateDisc A (2-((i-1)+1))`) with `ladderThetaA V` (at degree `i`, with
`V.eSrcA` and `α : TateDisc A (2-i)`).  Both the source
(`tateProfinite (homRep A C)`) and the target (`tateProfinite A`) degrees differ
only *propositionally* (`(i-1)+1 = i`), so the two incarnations sit over distinct
types and a two-sided `eqToHom` transport is unavoidable.

`ladderThetaA_deltaDegreeBridge` is the bridge.  It is stated over an abstract
degree `b` with `hb : b = i` (the assembly instantiates `b := (i-1)+1`,
`hb := by ring`), so the proof collapses both casts by `subst hb`.  Crucially the
value is **independent of the chosen source incarnation** `eSrcA'`: `thetaLeZeroCts`
consumes `eSrcA'` only through `eSrcA' x`, and here `x = eSrcA'.symm v`, so
`eSrcA' x = v` for *any* incarnation — no cone-leg law is needed. -/

section DeltaBridge

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticals C fmC hCd i hi A F R)

open scoped Classical in
/-- **δ-rung degree-transport bridge** (`dual:abstract`(i) Step 2 /
`prop:profinite-cup-compat`(v'-α)).  Reconciles the middle vertical `θ(A)` at the
rung degree `b` (with any source incarnation `eSrcA'`) with `ladderThetaA V` at
degree `i`, across the two-sided `eqToHom` transport `hb : b = i`.  The assembly of
`sq₂` instantiates `b := (i-1)+1`, `hb := by ring`, `v :=` the connecting `δ̂`
output, so the middle vertical `θ₃ (f₂ u)` (which carries `f₂`'s
`≫ eqToHom ((i-1)+1 = i)`) rewrites into `thetaDeltaLadderRung`'s `θ(A)` form.

The value does not depend on `eSrcA'` (see the section note): `thetaLeZeroCts` uses
`eSrcA'` only via `eSrcA' (eSrcA'.symm v) = v`. -/
-- blueprint.tex dual:abstract (i) Step 2 / prop:profinite-cup-compat (v'-α)
-- (δ-rung θ(A) degree transport)
theorem ladderThetaA_deltaDegreeBridge
    (b : ℤ) (hb : b = i) (hb1 : b ≤ 0)
    (eSrcA' : Additive ↥(homRepProfiniteGrp A C V.hlcA b hb1)
              ≃+ ↥(tateProfinite (homRep A C) b))
    (v : ↥(tateProfinite (homRep A C) b))
    (α : TateDisc A (2 - i)) :
    ladderThetaA V
        ((eqToHom (show tateProfinite (homRep A C) b
            = tateProfinite (homRep A C) i from by rw [hb])).hom v) α
      = thetaLeZeroCts A C fmC hCd b hb1 V.hlcA eSrcA' (eSrcA'.symm v)
          ((eqToHom (show tateProfinite A (2 - i)
              = tateProfinite A (2 - b) from by rw [hb])).hom α) := by
  subst hb
  rw [ladderThetaA_apply]
  simp only [eqToHom_refl, ModuleCat.id_apply, thetaLeZeroCts_apply_apply,
    AddEquiv.apply_symm_apply]

end DeltaBridge

/-! ## The δ-rung commuting square `sq₂` (`dual-4-4-squares-1`)

The connecting-rung square of the five-lemma ladder, carrying the genuine analytic
content (`prop:profinite-cup-compat`(v'-α)).  `sq₂ : g₂ (θ₂ u) = θ₃ (f₂ u)` with
`θ₂ = ladderThetaR Vim1`, `θ₃ = ladderThetaA Vi`,
`f₂ = ladderMapF2 (dualLevelCompactSES …) i hi`,
`g₂ = ladderMapG2 SA hSA hd₁ hd₂ hd₃ i hi`.

The upper connecting map `f₂` is the level-compact snake connecting map of the
dual sequence `groupCohomology.dualSC SA C`, bundled by `dualLevelCompactSES` so that
`(dualLevelCompactSES …).delta (i-1)` is *definitionally* the connecting map `δ̂`
of `ClassFieldTheory.thetaDeltaLadderRung` at `m = i-1` (DATA matching:
`IsLevelCompact` carries topology data, fed from the same witnesses).  The
degree-transport bridge `ladderThetaA_deltaDegreeBridge` reconciles the middle
vertical `θ(A)` across `(i-1)+1 = i`; the sign `(-1)^{|i-1|+1}` absorbed in
`ladderMapG2` is exactly `-(-1)^{|i-1|}`, moving the rung's coupled sign across. -/

section Square2

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {i : ℤ} {hi : i ≤ 0}

/-- **Canonical `LevelCompactSES` of the dual sequence `groupCohomology.dualSC SA C`**
(`dual-4-4-squares-1`).  Bundles the level-compact witnesses of the contravariant
dual short complex so that its connecting map `delta` is *definitionally* the `δ̂`
appearing in `ClassFieldTheory.thetaDeltaLadderRung` (`tateδLES … (dualSC SA C).f
(dualSC SA C).g … hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj`).  Feeding the rung the
same witnesses (`hLCd*/hcfd/hcgd/hLCsurj`) makes `delta = δ̂` by `rfl`, resolving
the `IsLevelCompact`-data-matching friction of `sq₂`. -/
-- blueprint.tex dual:abstract (i) Step 2 (dual sequence as level-compact Tate LES)
@[implicit_reducible]
noncomputable def dualLevelCompactSES (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (hSD : groupCohomology.DualLeftExact SA C)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g) :
    LevelCompactSES (groupCohomology.dualSC SA C).X₁ (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ where
  i := (groupCohomology.dualSC SA C).f
  j := (groupCohomology.dualSC SA C).g
  hij := (groupCohomology.dualSC SA C).zero
  hexact := hSD.exact
  hmono := (Rep.mono_iff_injective _).1 hSD.mono_f
  hA' := hLCd₁
  hA := hLCd₂
  hA'' := hLCd₃
  hi := hcfd
  hj := hcgd
  hUN := hLCsurj

/-- **Degree recast of the discrete positive-degree connecting map**
`tateProfiniteδPosDisc` (helper for `ladderSquare2`).  For `a = b` (both `≥ 1`)
with `a + 1 = t = b + 1`, the map at `a` postcomposed with `A₁ᵃ⁺¹ = A₁ᵗ` agrees with
the map at `b` sandwiched between the source cast `A₃ᵃ = A₃ᵇ` and target cast
`A₁ᵇ⁺¹ = A₁ᵗ`. -/
-- blueprint.tex dual:abstract (i) Step 2 (δ_A degree recast)
private lemma tateProfiniteδPosDisc_deg_cast
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (a b t : ℤ) (hab : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hat : a + 1 = t) (hbt : b + 1 = t)
    (x : ↥(tateProfinite S.X₃ a)) :
    (eqToHom (show tateProfinite S.X₁ (a + 1) = tateProfinite S.X₁ t from by rw [hat])).hom
        ((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ a ha).hom x)
      = (eqToHom (show tateProfinite S.X₁ (b + 1) = tateProfinite S.X₁ t from by rw [hbt])).hom
          ((tateProfiniteδPosDisc S hS hd₁ hd₂ hd₃ b hb).hom
            ((eqToHom (show tateProfinite S.X₃ a = tateProfinite S.X₃ b from by rw [hab])).hom
              x)) := by
  subst hab
  simp

open MonoidalCategory in
open scoped TensorProduct in
/-- **δ-rung commuting square `sq₂`** (`dual:abstract`(i) Step 2 /
`prop:profinite-cup-compat`(v'-α)): `g₂ (θ₂ u) = θ₃ (f₂ u)` for the extracted
ladder maps at `m = i-1`.  The middle vertical `θ₃ = ladderThetaA Vi` runs at
degree `i`, `θ₂ = ladderThetaR Vim1` at degree `i-1`; the connecting maps are the
upper snake `f₂` of `groupCohomology.dualSC SA C` and the sign-scaled `ℚ/ℤ`-dual `g₂` of the
A-side `δ_A`.  Reduces to `ClassFieldTheory.thetaDeltaLadderRung` at `m = i-1`
via the degree-transport bridge `ladderThetaA_deltaDegreeBridge` and the sign
identity `(-1)^{|i-1|+1} = -(-1)^{|i-1|}`; the eval cups are the canonical
witnesses `exists_evalCup_deltaRungHat`/`_deltaRungAlpha`.  Faithful to the
blueprint (no hypothesis added/dropped/weakened). -/
-- blueprint.tex dual:abstract (i) Step 2 (δ-rung square sq₂)
-- blueprint.tex prop:profinite-cup-compat (v'-α)
-- Length (~70 lines): necessary.  The analytic content is already extracted
-- (`thetaDeltaLadderRung`, the degree bridge `ladderThetaA_deltaDegreeBridge`, the
-- cast lemma `tateProfiniteδPosDisc_deg_cast`, the `ladderTheta*_apply`/`ladderMapF2_apply`
-- API); what remains is the bookkeeping that matches the ladder maps to the rung's
-- terms (one `have` per side: `hθR`, `hRHS`, `hLHS`), driven by the propositional degree
-- equality `(i-1)+1 = i` that no construction can make definitional.  The strategy is
-- direct (no circularity); the only generic step (`ℤ`-scalar through evaluation) now
-- uses Mathlib's `AddMonoidHom.zsmul_apply`.
theorem ladderSquare2
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃] [Module.Free ℤ SA.X₁]
    (hSD : groupCohomology.DualLeftExact SA C)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hCLC : IsLevelCompact C) (hCdiv : LayerUniversalNormsDivisible C)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hd₁ : IsDiscrete SA.X₁) (hd₂ : IsDiscrete SA.X₂) (hd₃ : IsDiscrete SA.X₃)
    (Vi : ThetaResolutionVerticals C fmC hCd i hi SA.X₃ SA.X₂ SA.X₁)
    (Vim1 : ThetaResolutionVerticals C fmC hCd (i - 1) (by omega) SA.X₃ SA.X₂ SA.X₁)
    (u : ↥(tateProfinite (homRep SA.X₁ C) (i - 1))) :
    ladderMapG2 SA hSA hd₁ hd₂ hd₃ i hi (ladderThetaR Vim1 u)
      = ladderThetaA Vi
          (ladderMapF2 (dualLevelCompactSES SA C hSD hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj)
            i hi u) := by
  classical
  have hm : i - 1 ≤ -1 := by omega
  have hb1 : (i - 1) + 1 ≤ 0 := by omega
  have hbi : (i - 1) + 1 = i := by ring
  set dS := dualLevelCompactSES SA C hSD hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj with hdSdef
  -- The canonical degree-`(i-1)+1` source incarnation of the `A`-corner (any
  -- incarnation gives the same value; see `ladderThetaA_deltaDegreeBridge`).
  set eA : Additive ↥(homRepProfiniteGrp SA.X₃ C Vi.hlcA ((i - 1) + 1) hb1)
      ≃+ ↥(tateProfinite (homRep SA.X₃ C) ((i - 1) + 1)) :=
    (homRepProfiniteTransportGrp SA.X₃ C Vi.hlcA ((i - 1) + 1) hb1).addEquiv with heAdef
  -- Canonical eval-cup witnesses of the δ-rung.
  obtain ⟨cupHat, hcupHat⟩ := exists_evalCup_deltaRungHat SA C (i - 1) hm
  obtain ⟨cupAlpha, hcupAlpha⟩ := exists_evalCup_deltaRungAlpha SA C (i - 1) hm
  -- Extensionality in the discrete argument `α`.
  apply ContinuousAddMonoidHom.ext
  intro α
  -- The transported evaluation point `α_rung : TateDisc SA.X₃ (2-((i-1)+1))`.
  set αr : ↥(tateProfinite SA.X₃ (2 - ((i - 1) + 1))) :=
    (eqToHom (show tateProfinite SA.X₃ (2 - i)
        = tateProfinite SA.X₃ (2 - ((i - 1) + 1)) from by rw [hbi])).hom α with hαrdef
  -- The rung identity at `m = i-1`, fed the dual sequence's own witnesses.
  have hrung := thetaDeltaLadderRung SA hSA C fmC hCd hSD
    hX₁free hX₁fin hX₂free hX₂fin hCLC hCdiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj
    UA hA₁ hA₂ hA₃ hd₁ hd₂ hd₃ (i - 1) hm cupHat cupAlpha hcupHat hcupAlpha
    Vi.hlcA Vim1.hlcR eA Vim1.eSrcR (Vim1.eSrcR.symm u) αr
  -- `θ(R)` in the rung is `ladderThetaR Vim1 u`.
  have hθR : ladderThetaR Vim1 u
      = thetaLeZeroCts SA.X₁ C fmC hCd (i - 1) (by omega) Vim1.hlcR Vim1.eSrcR
          (Vim1.eSrcR.symm u) := by
    rw [ladderThetaR_apply]
  -- RHS of the square = the rung's first (θ(A)∘δ̂) term, via the degree bridge.
  have hRHS : ladderThetaA Vi (ladderMapF2 dS i hi u) α
      = thetaLeZeroCts SA.X₃ C fmC hCd ((i - 1) + 1) hb1 Vi.hlcA eA
          (eA.symm ((dS.delta (i - 1) hm).hom u)) αr := by
    have hb := ladderThetaA_deltaDegreeBridge Vi ((i - 1) + 1) hbi hb1 eA
        ((dS.delta (i - 1) hm).hom u) α
    rw [show ladderMapF2 dS i hi u
          = (eqToHom (show tateProfinite (homRep SA.X₃ C) ((i - 1) + 1)
              = tateProfinite (homRep SA.X₃ C) i from by rw [hbi])).hom
              ((dS.delta (i - 1) hm).hom u) from ?_]
    · rw [hb]
    · exact ladderMapF2_apply dS i hi u
  -- LHS of the square, unfolded through the absorbed sign and the `δ_A` degree cast.
  have hLHS : ladderMapG2 SA hSA hd₁ hd₂ hd₃ i hi (ladderThetaR Vim1 u) α
      = -(((-1 : ℤ) ^ (i - 1).natAbs) •
          tateDual (M := SA.X₃) (M' := SA.X₁) (j := 2 - ((i - 1) + 1)) (j' := 2 - (i - 1))
            ((tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - ((i - 1) + 1)) (by omega) ≫
                eqToHom (show tateProfinite SA.X₁ ((2 - ((i - 1) + 1)) + 1)
                    = tateProfinite SA.X₁ (2 - (i - 1)) from by
                  rw [show (2 - ((i - 1) + 1)) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom)
            (ladderThetaR Vim1 u) αr) := by
    -- Move the absorbed ℤ-scalar out of both applications.
    have hψsmul : ∀ (n : ℤ) (ψ : TateDisc SA.X₃ (2 - i) →ₜ+ QModZd), (n • ψ) α = n • (ψ α) := by
      intro n ψ
      let ev : (TateDisc SA.X₃ (2 - i) →ₜ+ QModZd) →+ QModZd :=
        { toFun := fun ψ => ψ α, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_zsmul ev n ψ
    rw [ladderMapG2, AddMonoidHom.zsmul_apply, hψsmul, tateDual_apply, tateDual_apply]
    rw [show ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) = -((-1 : ℤ) ^ (i - 1).natAbs) from by
      rw [pow_succ, mul_neg_one], neg_smul]
    -- Reduce to the `δ_A` degree recast on the innermost argument.
    congr 1
    congr 1
    congr 1
    rw [hαrdef]
    exact tateProfiniteδPosDisc_deg_cast SA hSA hd₁ hd₂ hd₃ (2 - i) (2 - ((i - 1) + 1))
      (2 - (i - 1)) (by ring) (by omega) (by omega) (by ring) (by ring) α
  rw [hLHS, hRHS]
  rw [← hθR] at hrung
  simp only [AddEquiv.apply_symm_apply] at hrung
  rw [add_eq_zero_iff_eq_neg] at hrung
  exact hrung.symm

end Square2

end TateCohomology
