/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityNonposPrimary

/-!
# The `i ≤ 0` `p`-primary five-lemma ladder squares (`dual-5-1-3-3`)

Task `dual-5-1-3-3`.  The four `FiveLemmaLadder.sq*` commuting squares for the
`i ≤ 0`, `p`-primary five-lemma ladder of
`CFT/Duality/GeneralBijectivityNonposPrimary.lean` (`dual-5-1-3-1`): the `p`-primary
analogues of the non-primary `i ≤ 0` squares
`CFT.Duality.ladderSquareJ`/`ladderSquareIota`/`ladderSquare2`
(`CFT/Duality/GeneralBijectivityLadder.lean`) and the mirror of the pos `p`-primary
squares `ladderSquareJPos`/`ladderSquareIotaPos`
(`CFT/Duality/GeneralBijectivityPosPrimarySquares.lean`).

## Blueprint

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (`i ≤ 0`); cup–δ
compatibility `prop:profinite-cup-compat` (v'-α) for the connecting δ-rung.

## The squares

* **`ladderSquareJNonposPrimary`** — the `ρ`/`j`-rung functoriality square
  `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)`, consumed as `sq₄` at `Vi` (degree `i`) and
  `sq₁` at `Vim1` (degree `i-1`).
* **`ladderSquareIotaNonposPrimary`** — the `π`/`ι`-rung functoriality square
  `g₃ (θ(A)(p) u) = θ(F)(p) (f₃ u)`, consumed as `sq₃`.
* **`ladderSquare2NonposPrimary`** — the connecting δ-rung square
  `g₂ (θ(R)(p) u) = θ(A)(p) (f₂ u)`, consumed as `sq₂`.

## Proofs (a lossy reduction, no new analytic content)

The `p`-primary verticals `ladderThetaA/F/RNonposPrimary` are, by
`thetaLeZeroPrimaryMap_apply_apply`, the *same* `thetaLeZeroCts` pairing evaluated
on the coercions of the `p`-Sylow-comap source and the `p`-primary target; the
lower maps are `ContinuousAddMonoidHom.compLeft` of the `primaryComponentMap`
restriction of the very same A-side maps (`primaryComponentMap_coe`); and the upper
maps are the `p`-Sylow-comap restrictions of the same level-compact Tate maps
(`sylowComapUpperRestrict_coe`).  So each `p`-primary square, evaluated at a target
`p`-primary character `y`, is *definitionally* the corresponding non-primary square
(over `V.toThetaResolutionVerticals`) evaluated at the coercion `↑y`, with the
non-primary source argument taken to be `V.eSrc· ↑u`.  The genuine cup–δ
compatibility (`prop:profinite-cup-compat` (ii)/(v'-α)) is entirely carried by the
consumed non-primary squares `ladderSquareJ`/`ladderSquareIota`/`ladderSquare2`; this
module adds only the `p`-part restriction glue.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ThetaResolutionVerticalsNonposPrimary

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsNonposPrimary C fmC hCd p i hi A F R)

/-- **Forget the prime `p`**: the underlying non-primary `ThetaResolutionVerticals`
bundle (`dual:abstract`(ii) Step 3).  Every field carries across unchanged, so the
non-primary squares `ladderSquareJ`/`ladderSquareIota`/`ladderSquare2` apply to it
and the `p`-primary squares reduce to them on coercions. -/
-- blueprint.tex dual:abstract (ii) Step 3 (forget p: underlying non-primary ladder bundle)
noncomputable def toThetaResolutionVerticals :
    ThetaResolutionVerticals C fmC hCd i hi A F R where
  hAd := V.hAd
  hFd := V.hFd
  hRd := V.hRd
  ρ := V.ρ
  π := V.π
  hρπ := V.hρπ
  hSE := V.hSE
  hlcA := V.hlcA
  hlcF := V.hlcF
  hlcR := V.hlcR
  eSrcA := V.eSrcA
  hSrcπA := V.hSrcπA
  eSrcF := V.eSrcF
  hSrcπF := V.hSrcπF
  eSrcR := V.eSrcR
  hSrcπR := V.hSrcπR

@[simp] lemma toThetaResolutionVerticals_hlcA :
    V.toThetaResolutionVerticals.hlcA = V.hlcA := rfl
@[simp] lemma toThetaResolutionVerticals_hlcF :
    V.toThetaResolutionVerticals.hlcF = V.hlcF := rfl
@[simp] lemma toThetaResolutionVerticals_hlcR :
    V.toThetaResolutionVerticals.hlcR = V.hlcR := rfl
@[simp] lemma toThetaResolutionVerticals_eSrcA :
    V.toThetaResolutionVerticals.eSrcA = V.eSrcA := rfl
@[simp] lemma toThetaResolutionVerticals_eSrcF :
    V.toThetaResolutionVerticals.eSrcF = V.eSrcF := rfl
@[simp] lemma toThetaResolutionVerticals_eSrcR :
    V.toThetaResolutionVerticals.eSrcR = V.eSrcR := rfl
@[simp] lemma toThetaResolutionVerticals_rho :
    V.toThetaResolutionVerticals.ρ = V.ρ := rfl
@[simp] lemma toThetaResolutionVerticals_pi :
    V.toThetaResolutionVerticals.π = V.π := rfl

-- BUMP: `TateDisc M j` is a `def`-wrapped carrier (`≡ ↥(tateProfinite M j)` only at
-- `default`); `simp only [tateDual_apply, …] at h` no longer fires and the `exact h` closer
-- mismatches at `implicit` transparency under Lean v4.35's `respectTransparency.types` (BUMP.md A.1).
set_option backward.isDefEq.respectTransparency.types false in
open MonoidalCategory in
/-- **`j`-rung functoriality square, `i ≤ 0` `p`-primary** (`dual:abstract`(ii)
Step 3 / `prop:profinite-cup-compat`(ii)): `g₄ (θ(F)(p) u) = θ(R)(p) (f₄ u)` for the
extracted `i ≤ 0` `p`-primary ladder maps, with `f₄ = ladderMapF4NonposPrimary S p i`
(`= (S.mapj i)(p) = (tateProfiniteMap ((pre ρ).app C) i)(p)` once
`hSj : S.j = (pre ρ).app C`), `θ(F)(p) = ladderThetaFNonposPrimary V`,
`θ(R)(p) = ladderThetaRNonposPrimary V`, and `g₄ = ladderMapGrhoNonposPrimary V.ρ (2-i) p`.
The assembly uses this at `Vi` (for `sq₄`, degree `i`) and at `Vim1` (for `sq₁`,
degree `i-1`).  Reduces on coercions to the non-primary
`CFT.Duality.ladderSquareJ` over `V.toThetaResolutionVerticals`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (j-rung square sq₁/sq₄; prop:profinite-cup-compat (ii))
theorem ladderSquareJNonposPrimary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSj : S.j = (MonoidalClosed.pre V.ρ).app C)
    (u : ↥((tateHomRepPSylow F C p i).comap V.eSrcF.toAddMonoidHom)) :
    ladderMapGrhoNonposPrimary V.ρ (2 - i) p (V.ladderThetaFNonposPrimary u)
      = V.ladderThetaRNonposPrimary
          (ladderMapF4NonposPrimary S p i hi V.hlcF V.hlcR V.eSrcF V.eSrcR u) := by
  apply ContinuousAddMonoidHom.ext
  intro y
  have h := DFunLike.congr_fun
    (ladderSquareJ V.toThetaResolutionVerticals S hSj
      (V.toThetaResolutionVerticals.eSrcF
        (u : Additive ↥(homRepProfiniteGrp F C V.hlcF i hi))))
    (y : TateDisc R (2 - i))
  simp only [ladderMapGrho, ladderThetaF, ladderThetaR, ladderMapF4,
    tateDual_apply, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.symm_apply_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
open MonoidalCategory in
/-- **`ι`-rung functoriality square, `i ≤ 0` `p`-primary** (`dual:abstract`(ii)
Step 3 / `prop:profinite-cup-compat`(ii)): `g₃ (θ(A)(p) u) = θ(F)(p) (f₃ u)` for the
extracted `i ≤ 0` `p`-primary ladder maps, with `f₃ = ladderMapF3NonposPrimary S p i`
(`= (S.mapι i)(p) = (tateProfiniteMap ((pre π).app C) i)(p)` once
`hSi : S.i = (pre π).app C`), `θ(A)(p) = ladderThetaANonposPrimary V`,
`θ(F)(p) = ladderThetaFNonposPrimary V`, and `g₃ = ladderMapGpiNonposPrimary V.π (2-i) p`.
The assembly uses this at `Vi` (for `sq₃`).  Reduces on coercions to the non-primary
`CFT.Duality.ladderSquareIota` over `V.toThetaResolutionVerticals`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (ι-rung square sq₃; prop:profinite-cup-compat (ii))
theorem ladderSquareIotaNonposPrimary
    (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C))
    (hSi : S.i = (MonoidalClosed.pre V.π).app C)
    (u : ↥((tateHomRepPSylow A C p i).comap V.eSrcA.toAddMonoidHom)) :
    ladderMapGpiNonposPrimary V.π (2 - i) p (V.ladderThetaANonposPrimary u)
      = V.ladderThetaFNonposPrimary
          (ladderMapF3NonposPrimary S p i hi V.hlcA V.hlcF V.eSrcA V.eSrcF u) := by
  apply ContinuousAddMonoidHom.ext
  intro y
  have h := DFunLike.congr_fun
    (ladderSquareIota V.toThetaResolutionVerticals S hSi
      (V.toThetaResolutionVerticals.eSrcA
        (u : Additive ↥(homRepProfiniteGrp A C V.hlcA i hi))))
    (y : TateDisc F (2 - i))
  simp only [ladderMapGpi, ladderThetaA, ladderThetaF, ladderMapF3,
    tateDual_apply, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    AddEquiv.symm_apply_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
open MonoidalCategory in
open scoped TensorProduct in
/-- **δ-rung commuting square `sq₂`, `i ≤ 0` `p`-primary** (`dual:abstract`(ii)
Step 3 / `prop:profinite-cup-compat`(v'-α)): `g₂ (θ₂(p) u) = θ₃(p) (f₂ u)` for the
extracted `i ≤ 0` `p`-primary ladder maps at `m = i-1`.  The middle vertical
`θ₃(p) = ladderThetaANonposPrimary Vi` runs at degree `i`, `θ₂(p) =
ladderThetaRNonposPrimary Vim1` at degree `i-1`; the connecting maps are the upper
snake `f₂ = ladderMapF2NonposPrimary` of `Cup.dualSC SA C` and the sign-scaled
topological `ℚ/ℤ`-dual `g₂ = ladderMapG2NonposPrimary` of the A-side `δ_A`
(`S.X₁ = SA.X₁ = R`, `S.X₃ = SA.X₃ = A`).

`p`-primary analogue of `CFT.Duality.ladderSquare2`
(`CFT/Duality/GeneralBijectivityLadder.lean`); reduces (on the `p`-primary target
coercion `↑y` and the `p`-Sylow-comap source coercion `↑u`) to it over
`Vi.toThetaResolutionVerticals`/`Vim1.toThetaResolutionVerticals`.  Both the
connecting sign `(-1)^{|i-1|+1}` and the whole cup–δ compatibility
(`prop:profinite-cup-compat`(v'-α)) are carried by the consumed non-primary
`ladderSquare2`; this adds only the `p`-part restriction glue.  Faithful to the
blueprint (no hypothesis added/dropped/weakened). -/
-- blueprint.tex dual:abstract (ii) Step 3 (δ-rung square sq₂, p-primary)
-- blueprint.tex prop:profinite-cup-compat (v'-α)
theorem ladderSquare2NonposPrimary
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃] [Module.Free ℤ SA.X₁]
    (hSD : Cup.DualLeftExact SA C)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hCLC : IsLevelCompact C) (hCdiv : LayerUniversalNormsDivisible C)
    (hLCd₁ : IsLevelCompact (Cup.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (Cup.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (Cup.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (Cup.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (Cup.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hd₁ : IsDiscrete SA.X₁) (hd₂ : IsDiscrete SA.X₂) (hd₃ : IsDiscrete SA.X₃)
    (Vi : ThetaResolutionVerticalsNonposPrimary C fmC hCd p i hi SA.X₃ SA.X₂ SA.X₁)
    (Vim1 : ThetaResolutionVerticalsNonposPrimary C fmC hCd p (i - 1) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (him1 : i - 1 ≤ 0) (hd : i - 1 ≤ -1)
    (u : ↥((tateHomRepPSylow SA.X₁ C p (i - 1)).comap Vim1.eSrcR.toAddMonoidHom)) :
    ladderMapG2NonposPrimary SA hSA hd₁ hd₂ hd₃ p i hi (Vim1.ladderThetaRNonposPrimary u)
      = Vi.ladderThetaANonposPrimary
          (ladderMapF2NonposPrimary
            (dualLevelCompactSES SA C hSD hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj)
            p i hi him1 hd Vim1.hlcR Vi.hlcA Vim1.eSrcR Vi.eSrcA u) := by
  apply ContinuousAddMonoidHom.ext
  intro y
  have h := DFunLike.congr_fun
    (ladderSquare2 SA hSA hSD hX₁free hX₁fin hX₂free hX₂fin hCLC hCdiv
      hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj UA hA₁ hA₂ hA₃ hd₁ hd₂ hd₃
      Vi.toThetaResolutionVerticals Vim1.toThetaResolutionVerticals
      (Vim1.toThetaResolutionVerticals.eSrcR
        (u : Additive ↥(homRepProfiniteGrp SA.X₁ C Vim1.hlcR (i - 1) him1))))
    (y : TateDisc SA.X₃ (2 - i))
  simp only [ladderThetaR, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply, AddEquiv.symm_apply_apply] at h
  -- `ladderMapG2NonposPrimary` and `ladderMapG2` are the same connecting sign
  -- `n = (-1)^{|i-1|+1}` times the ℚ/ℤ-dual of the *same* `δ_A`; push the sign
  -- through the two evaluations (`map_zsmul` on evaluation `AddMonoidHom`s), then
  -- the unsigned duals agree definitionally on the `p`-primary coercion (exactly
  -- as in the functoriality squares above).
  have hhpush : ∀ (m : ℤ) (T : (TateDisc SA.X₁ (2 - (i - 1)) →ₜ+ QModZd)
        →+ (TateDisc SA.X₃ (2 - i) →ₜ+ QModZd))
      (g : TateDisc SA.X₁ (2 - (i - 1)) →ₜ+ QModZd),
      ((m • T) g) (y : TateDisc SA.X₃ (2 - i))
        = m • ((T g) (y : TateDisc SA.X₃ (2 - i))) := by
    intro m T g
    exact map_zsmul
      ({ toFun := fun T : (TateDisc SA.X₁ (2 - (i - 1)) →ₜ+ QModZd)
            →+ (TateDisc SA.X₃ (2 - i) →ₜ+ QModZd) =>
              (T g) (y : TateDisc SA.X₃ (2 - i)),
          map_zero' := rfl, map_add' := fun _ _ => rfl } : _ →+ QModZd) m T
  -- push the sign out of the non-primary (h) side, an `AddMonoidHom`-level smul.
  rw [ladderMapG2] at h
  simp only [hhpush] at h
  -- push the sign out of the primary (goal) side via an evaluation `AddMonoidHom`
  -- (`map_zsmul`); the unsigned value is defeq to the (symm-cancelled) unsigned
  -- value on the non-primary side (as in the functoriality squares above).
  have hgL : ladderMapG2NonposPrimary SA hSA hd₁ hd₂ hd₃ p i hi
        (Vim1.ladderThetaRNonposPrimary u) y
      = ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) •
          (thetaLeZeroCts SA.X₁ C fmC hCd (i - 1) (by omega) Vim1.hlcR Vim1.eSrcR (↑u)
            ((show TateDisc SA.X₃ (2 - i) →+ TateDisc SA.X₁ (2 - (i - 1)) from
              (tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
              eqToHom (by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom)
              (↑y : TateDisc SA.X₃ (2 - i)))) := by
    rw [ladderMapG2NonposPrimary]
    simp only [ContinuousAddMonoidHom.coe_toAddMonoidHom]
    exact map_zsmul
      ({ toFun := fun F => (F (Vim1.ladderThetaRNonposPrimary u)) y,
          map_zero' := rfl, map_add' := fun _ _ => rfl } : _ →+ QModZd)
      ((-1 : ℤ) ^ ((i - 1).natAbs + 1))
      (ContinuousAddMonoidHom.compLeft QModZd
        ⟨primaryComponentMap
            (show TateDisc SA.X₃ (2 - i) →+ TateDisc SA.X₁ (2 - (i - 1)) from
              (tateProfiniteδPosDisc SA hSA hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
              eqToHom (by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom) p,
          continuous_of_discreteTopology⟩).toAddMonoidHom
  rw [hgL]
  exact h

end ThetaResolutionVerticalsNonposPrimary

end CFT.Duality

