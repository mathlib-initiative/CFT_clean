/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.Abstract

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityPos


/-!
# Vertical side of the seam (`i = 1`) `p`-primary bijectivity ladder
(`dual-5-3-1-1-1-1`)

Task `dual-5-3-1-1-1-1`.  The VERTICAL side of the `i = 1` seam, `p`-primary
five-lemma ladder (blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3,
degree `i = 1`).  This is the seam analog of `ThetaResolutionVerticals`
(`CFT/ClassFormations/TateLESFiveLemmaPackage.lean`, `i ≤ 0`) and
`ThetaResolutionVerticalsPos` (`CFT/Duality/GeneralBijectivityPosPrimary.lean`,
`i ≥ 2`): the incarnation-data bundle, the `θ`-verticals at the seam node, and
the F/R corner-bijectivity re-exports.

## Seam subtlety

The middle vertical `θ₃` sits at `Hom(A,C)` degree `1` — the restricted
`thetaOnePrimaryMap A C fmC hCd p` (`CFT/Duality/PrimaryComponentOneIso.lean`),
which needs **no** incarnation.  The flanking F/R corners straddle the seam
`Ĥ⁰ → Ĥ¹`, so the corner `θ`-maps live in THREE different regimes with different
incarnation data:

* degree `0` neighbor: `thetaLeZeroPrimaryMap` (`i ≤ 0` regime,
  `CFT/Duality/PrimaryComponentPackaging.lean`) — source `p`-Sylow comap subgroup
  `(tateHomRepPSylow M C p 0).comap eSrc0M.toAddMonoidHom` through a SOURCE
  incarnation `eSrc0M`/`hSrc0πM` (`homRepProfiniteGrp M C hlcM 0 (le_refl 0)`);
* degree `1` middle: `thetaOnePrimaryMap` (`i = 1`, no incarnation);
* degree `2` neighbor: `thetaGeTwoPrimaryMap` (`i ≥ 2` regime,
  `CFT/Duality/Abstract.lean`) — target `p`-Sylow comap through a TARGET
  incarnation `eTgt2M`/`hTgt2πM` (`tateProfiniteProfiniteGrp M (2 - 2) …`).

## This module (`dual-5-3-1-1-1-1`, defs)

* **`ThetaResolutionVerticalsOne`** — the incarnation-data bundle packaging the
  presentation `0 → R → F → A → 0` and, per corner `M ∈ {A, F, R}`, the degree-`0`
  SOURCE incarnation (`hlcM`, `eSrc0M`, `hSrc0πM`) and the degree-`2` TARGET
  incarnation (`eTgt2M`, `hTgt2πM`), plus the `p`-primary hypotheses `hp`, `hpG`,
  `hCp`.
* the three `θ`-verticals read through the bundle: the middle `ladderThetaAOne`
  (`= thetaOnePrimaryMap A C fmC hCd p`); the degree-`0` neighbors
  `ladderThetaFZero`/`ladderThetaRZero`; the degree-`2` neighbors
  `ladderThetaFTwo`/`ladderThetaRTwo`.
* the F/R corner-bijectivity re-exports of the `ℤ`-free corner isos already proved
  at degrees `0` (`thetaLeZeroCts_bijective_free`), `1` (`thetaOneCts_bijective`),
  and `2` (`thetaGeTwoCts_bijective_free`).

Every declaration elaborates in isolation well under the elaboration budget
(`ELABORATION.md`); the eventual `dual-5-3-1-1` assembly references these pieces by
*name* and never `whnf`-unfolds the whole map stack in one shot.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The incarnation-data bundle `ThetaResolutionVerticalsOne`

Analog of `ThetaResolutionVerticals` (`i ≤ 0`) and `ThetaResolutionVerticalsPos`
(`i ≥ 2`), but for the seam `i = 1`.  Because the flanking corners straddle the
seam `Ĥ⁰ → Ĥ¹`, the bundle carries, per corner `M ∈ {A, F, R}`, **both** the
degree-`0` SOURCE incarnation (`i ≤ 0` regime, consumed by `thetaLeZeroPrimaryMap`
/ `thetaLeZeroCts`) and the degree-`2` TARGET incarnation (`i ≥ 2` regime,
consumed by `thetaGeTwoPrimaryMap` / `thetaGeTwoCts`).  The degree-`1` middle
vertical needs no incarnation.  The `p`-primary hypotheses `hp`, `hpG`, `hCp` are
the seam hypotheses of `dual:abstract`(ii). -/

-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (θ-vertical incarnation, i = 1 seam)
structure ThetaResolutionVerticalsOne (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : IsDiscrete C) (p : ℕ)
    (A F R : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    [Module.Finite ℤ R] [Module.Free ℤ R] where
  /-- `A` is a discrete `G`-module. -/
  hAd : IsDiscrete A
  /-- `F` is a discrete `G`-module. -/
  hFd : IsDiscrete F
  /-- `R` is a discrete `G`-module. -/
  hRd : IsDiscrete R
  /-- The inclusion `R → F`. -/
  ρ : R ⟶ F
  /-- The projection `F → A`. -/
  π : F ⟶ A
  /-- The composite `ρ ≫ π` is zero. -/
  hρπ : ρ ≫ π = 0
  /-- The presentation `0 → R → F → A → 0` is short exact. -/
  hSE : (ShortComplex.mk ρ π hρπ).ShortExact
  -- degree-`0` SOURCE incarnations (`i ≤ 0` regime)
  /-- `Hom(A,C)` is level-compact. -/
  hlcA : IsLevelCompact (homRep A C)
  /-- `Hom(F,C)` is level-compact. -/
  hlcF : IsLevelCompact (homRep F C)
  /-- `Hom(R,C)` is level-compact. -/
  hlcR : IsLevelCompact (homRep R C)
  /-- Projection-compatible profinite incarnation of the `A`-corner degree-`0`
  source. -/
  eSrc0A : Additive ↥(homRepProfiniteGrp A C hlcA 0 (le_refl 0))
      ≃+ ↥(tateProfinite (homRep A C) 0)
  /-- Cone-leg law of `eSrc0A`. -/
  hSrc0πA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA 0 (le_refl 0))),
      (tateProfiniteπ (homRep A C) 0 (le_refl 0) U) (eSrc0A (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram A C hlcA 0 (le_refl 0)) U a
  /-- Projection-compatible profinite incarnation of the `F`-corner degree-`0`
  source. -/
  eSrc0F : Additive ↥(homRepProfiniteGrp F C hlcF 0 (le_refl 0))
      ≃+ ↥(tateProfinite (homRep F C) 0)
  /-- Cone-leg law of `eSrc0F`. -/
  hSrc0πF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF 0 (le_refl 0))),
      (tateProfiniteπ (homRep F C) 0 (le_refl 0) U) (eSrc0F (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram F C hlcF 0 (le_refl 0)) U a
  /-- Projection-compatible profinite incarnation of the `R`-corner degree-`0`
  source. -/
  eSrc0R : Additive ↥(homRepProfiniteGrp R C hlcR 0 (le_refl 0))
      ≃+ ↥(tateProfinite (homRep R C) 0)
  /-- Cone-leg law of `eSrc0R`. -/
  hSrc0πR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR 0 (le_refl 0))),
      (tateProfiniteπ (homRep R C) 0 (le_refl 0) U) (eSrc0R (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram R C hlcR 0 (le_refl 0)) U a
  -- degree-`2` TARGET incarnations (`i ≥ 2` regime, target degree `2 - 2 = 0`)
  /-- Projection-compatible profinite incarnation of the `A`-corner degree-`2`
  target `Ĥ²⁻²(G,A)`. -/
  eTgt2A : Additive ↥(tateProfiniteProfiniteGrp A (2 - 2) (by norm_num))
      ≃+ ↥(tateProfinite A (2 - 2))
  /-- Cone-leg law of `eTgt2A`. -/
  hTgt2πA : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp A (2 - 2) (by norm_num))),
      (tateProfiniteπ A (2 - 2) (by norm_num) U) (eTgt2A (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram A (2 - 2) (by norm_num)
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a
  /-- Projection-compatible profinite incarnation of the `F`-corner degree-`2`
  target `Ĥ²⁻²(G,F)`. -/
  eTgt2F : Additive ↥(tateProfiniteProfiniteGrp F (2 - 2) (by norm_num))
      ≃+ ↥(tateProfinite F (2 - 2))
  /-- Cone-leg law of `eTgt2F`. -/
  hTgt2πF : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp F (2 - 2) (by norm_num))),
      (tateProfiniteπ F (2 - 2) (by norm_num) U) (eTgt2F (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram F (2 - 2) (by norm_num)
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a
  /-- Projection-compatible profinite incarnation of the `R`-corner degree-`2`
  target `Ĥ²⁻²(G,R)`. -/
  eTgt2R : Additive ↥(tateProfiniteProfiniteGrp R (2 - 2) (by norm_num))
      ≃+ ↥(tateProfinite R (2 - 2))
  /-- Cone-leg law of `eTgt2R`. -/
  hTgt2πR : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp R (2 - 2) (by norm_num))),
      (tateProfiniteπ R (2 - 2) (by norm_num) U) (eTgt2R (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram R (2 - 2) (by norm_num)
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a
  -- `p`-primary seam hypotheses (`dual:abstract`(ii))
  /-- `p` is prime. -/
  hp : p.Prime
  /-- `p^∞ ∣ #G`. -/
  hpG : PInftyDvdCard G p
  /-- `C` is `p`-divisible. -/
  hCp : IsPDivisible C p

namespace ThetaResolutionVerticalsOne

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsOne C fmC hCd p A F R)

/-! ## The `θ`-verticals at the seam node (across the three regimes)

The middle vertical `θ₃` is at degree `1` (the `A`-corner, `thetaOnePrimaryMap`,
no incarnation).  The flanking F/R verticals are read through the bundle
incarnations at the two neighbouring seam degrees `0` (SOURCE incarnation) and `2`
(TARGET incarnation). -/

/-- **Middle vertical `θ₃ = θ₁(A)(p)`** (`dual:abstract`(ii) Step 3, seam degree
`1`): the restricted `p`-primary adjoint map `thetaOnePrimaryMap` of the
`A`-corner.  Needs no incarnation (degree `1` is neither the `i ≤ 0` nor the
`i ≥ 2` regime). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (middle vertical θ₁(A)(p), i = 1)
noncomputable def ladderThetaAOne :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p) →+
      (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd) :=
  thetaOnePrimaryMap A C fmC hCd p

/-- **Degree-`0` neighbour `θ(F)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free
corner, `i ≤ 0` regime): the restricted `p`-primary adjoint map
`thetaLeZeroPrimaryMap` of the `F`-corner at seam degree `0`, read through the
SOURCE incarnation `eSrc0F`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (degree-0 neighbour θ(F)(p))
@[implicit_reducible]
noncomputable def ladderThetaFZero :
    ↥((tateHomRepPSylow F C p 0).comap V.eSrc0F.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc F (2 - 0)) p) →ₜ+ QModZd) :=
  thetaLeZeroPrimaryMap F C fmC hCd p 0 (le_refl 0) V.hlcF V.eSrc0F

/-- **Degree-`0` neighbour `θ(R)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free
corner, `i ≤ 0` regime): the restricted `p`-primary adjoint map
`thetaLeZeroPrimaryMap` of the `R`-corner at seam degree `0`, read through
`eSrc0R`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (degree-0 neighbour θ(R)(p))
@[implicit_reducible]
noncomputable def ladderThetaRZero :
    ↥((tateHomRepPSylow R C p 0).comap V.eSrc0R.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc R (2 - 0)) p) →ₜ+ QModZd) :=
  thetaLeZeroPrimaryMap R C fmC hCd p 0 (le_refl 0) V.hlcR V.eSrc0R

/-- **Degree-`2` neighbour `θ(F)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free
corner, `i ≥ 2` regime): the restricted `p`-primary adjoint map
`thetaGeTwoPrimaryMap` of the `F`-corner at seam degree `2`, read through the
TARGET incarnation `eTgt2F`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (degree-2 neighbour θ(F)(p))
noncomputable def ladderThetaFTwo :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep F C) 2) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite F (2 - 2))).comap
          V.eTgt2F.toAddMonoidHom) →ₜ+ QModZd) :=
  thetaGeTwoPrimaryMap F C fmC hCd p 2 (by norm_num) (by norm_num) V.eTgt2F V.hTgt2πF

/-- **Degree-`2` neighbour `θ(R)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free
corner, `i ≥ 2` regime): the restricted `p`-primary adjoint map
`thetaGeTwoPrimaryMap` of the `R`-corner at seam degree `2`, read through
`eTgt2R`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (degree-2 neighbour θ(R)(p))
noncomputable def ladderThetaRTwo :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep R C) 2) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite R (2 - 2))).comap
          V.eTgt2R.toAddMonoidHom) →ₜ+ QModZd) :=
  thetaGeTwoPrimaryMap R C fmC hCd p 2 (by norm_num) (by norm_num) V.eTgt2R V.hTgt2πR

/-! ## The F/R corner-bijectivity re-exports (`ℤ`-free corner isos)

Re-exports of the already-proved `ℤ`-free corner isos of the full continuous
adjoint maps at the three seam degrees, one per flanking corner `M ∈ {F, R}`.  The
`dual-5-3-1-1` assembly instantiates these at the degrees dictated by the seam
five-lemma diagram. -/

/-- **`θ(F)` degree-`0` corner iso** (`ℤ`-free, `dual-4-3-2`): the full `F`-corner
adjoint `thetaLeZeroCts F C … eSrc0F` is bijective; re-export of
`thetaLeZeroCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i ≤ 0 (F-corner degree-0 iso)
theorem thetaFZero_bijective :
    Function.Bijective (thetaLeZeroCts F C fmC hCd 0 (le_refl 0) V.hlcF V.eSrc0F) :=
  thetaLeZeroCts_bijective_free F C V.hFd fmC hCd 0 (le_refl 0) V.hlcF V.eSrc0F V.hSrc0πF

/-- **`θ(R)` degree-`0` corner iso** (`ℤ`-free, `dual-4-3-2`): the full `R`-corner
adjoint `thetaLeZeroCts R C … eSrc0R` is bijective; re-export of
`thetaLeZeroCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i ≤ 0 (R-corner degree-0 iso)
theorem thetaRZero_bijective :
    Function.Bijective (thetaLeZeroCts R C fmC hCd 0 (le_refl 0) V.hlcR V.eSrc0R) :=
  thetaLeZeroCts_bijective_free R C V.hRd fmC hCd 0 (le_refl 0) V.hlcR V.eSrc0R V.hSrc0πR

include V in
/-- **`θ(F)` degree-`1` corner iso** (`ℤ`-free, `dual-4-2`, seam degree): the full
`F`-corner adjoint `thetaOneCts F C fmC hCd` is bijective; re-export of
`thetaOneCts_bijective` (already sorry-free). -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i = 1 (F-corner degree-1 iso)
theorem thetaFOne_bijective :
    Function.Bijective (thetaOneCts F C fmC hCd) :=
  thetaOneCts_bijective F C V.hFd fmC hCd

include V in
/-- **`θ(R)` degree-`1` corner iso** (`ℤ`-free, `dual-4-2`, seam degree): the full
`R`-corner adjoint `thetaOneCts R C fmC hCd` is bijective; re-export of
`thetaOneCts_bijective`. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i = 1 (R-corner degree-1 iso)
theorem thetaROne_bijective :
    Function.Bijective (thetaOneCts R C fmC hCd) :=
  thetaOneCts_bijective R C V.hRd fmC hCd

/-- **`θ(F)` degree-`2` corner iso** (`ℤ`-free, `dual-4-3-3`): the full `F`-corner
adjoint `thetaGeTwoCts F C … eTgt2F` is bijective; re-export of
`thetaGeTwoCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i ≥ 2 (F-corner degree-2 iso)
theorem thetaFTwo_bijective :
    Function.Bijective
      (thetaGeTwoCts F C fmC hCd 2 (by norm_num) (by norm_num) V.eTgt2F V.hTgt2πF) :=
  thetaGeTwoCts_bijective_free F C V.hFd fmC hCd 2 (by norm_num) (by norm_num) V.eTgt2F V.hTgt2πF

/-- **`θ(R)` degree-`2` corner iso** (`ℤ`-free, `dual-4-3-3`): the full `R`-corner
adjoint `thetaGeTwoCts R C … eTgt2R` is bijective; re-export of
`thetaGeTwoCts_bijective_free`. -/
-- blueprint.tex dual:abstract (i), ℤ-free branch, i ≥ 2 (R-corner degree-2 iso)
theorem thetaRTwo_bijective :
    Function.Bijective
      (thetaGeTwoCts R C fmC hCd 2 (by norm_num) (by norm_num) V.eTgt2R V.hTgt2πR) :=
  thetaGeTwoCts_bijective_free R C V.hRd fmC hCd 2 (by norm_num) (by norm_num) V.eTgt2R V.hTgt2πR

end ThetaResolutionVerticalsOne

end TateCohomology
