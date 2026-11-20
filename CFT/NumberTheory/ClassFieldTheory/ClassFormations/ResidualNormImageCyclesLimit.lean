/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageChainsTermLimit


/-!
# Part 9 (residual): the cycle (`ker d`) functor commutes with the coefficient limit

This module is the **residual-rep analogue** of
`CFT/ClassFormations/NormImageCyclesLimit.lean`
(`cyclesDiagram`, `cyclesDiagram_map`, `cyclesCone`, `cyclesConeIsLimit` and the
`iCycles`/differential-commutation helpers).  It builds on the residual
chain-term limit from `ResidualNormImageChainsTermLimit.lean`
(`residualChainsTermDiagram`/`residualChainsTermCone`/
`residualChainsTermConeIsLimit`).

The point (limits commute with limits): `Zₙ A = (inhomogeneousChains A).cycles n`
is a *kernel* — a limit — namely the kernel of the differential
`d : Cₙ ⟶ Cₘ` (`m = (ComplexShape.down ℕ).next n`).  The differential is a natural
transformation between the residual chain-term diagrams at degrees `n` and `m`
(`chainsMap` is a chain map, so it commutes with `d`, `HomologicalComplex.Hom.comm`),
and both of those diagrams are limits (`residualChainsTermConeIsLimit` at `n` and
`m`).  Hence the kernel of the induced map on the limit apexes is again a limit.

Concretely the lift of a cone `s` over the residual cycle diagram is built by
corestricting the degree-`n` residual chain-term lift into the cycles:
post-compose the legs of `s` with the mono `iCycles`, lift through
`residualChainsTermConeIsLimit U n` to a map `ℓ : s.pt ⟶ Cₙ(UN)`, check
`ℓ ≫ d = 0` (each degree-`m` chain-term leg kills it, and those legs are jointly
mono because degree `m` is a limit), then take `liftCycles ℓ`.  `fac`/`uniq`
cancel the mono `iCycles` and reduce to the chain-term limit's universal property.

## Contents

* `residualCyclesDiagram F U n` — the `ModuleCat k`-valued cofiltered cycle
  diagram `V ↦ groupHomology.cycles (residualNormImageRep F V.2) n`, transitions
  `cyclesMap`.
* `residualCyclesCone F hlc U n`, `residualCyclesConeIsLimit F hlc U n` — the
  universal-norms cone on the residual cycle diagram (apex
  `groupHomology.cycles (layerUniversalNormsRep A U) n`) and the `IsLimit`
  witness.

## Reuse

`residualChainsTermDiagram`, `residualChainsTermCone`,
`residualChainsTermConeIsLimit` (`ResidualNormImageChainsTermLimit.lean`);
`groupHomology.cycles`, `groupHomology.cyclesMap`, `cyclesMap_id`,
`cyclesMap_id_comp`; `HomologicalComplex.iCycles`, `cyclesMap_i`, `liftCycles`,
`liftCycles_i`, `iCycles_d`, `Mono (iCycles)`; `HomologicalComplex.Hom.comm`;
`residualNormImageTowerIncl(_self/_comp)`, `residualUniversalNormsToNormImage`
(+ `_comp_towerIncl`).  Mirrors `NormImageCyclesLimit.lean` closely.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}

/-! ## The residual cycle cofiltered diagram -/

/-- The **residual cycle cofiltered diagram** in degree `n`:
`F : {V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ groupHomology.cycles (N_{U/V} A(V)) n` and a morphism `V ⟶ W` (`V ≤ W`) to
the induced map on cycles `groupHomology.cyclesMap (𝟙 (G ⧸ U))
(residualNormImageTowerIncl F …) n`.  Functoriality is `cyclesMap_id`/
`cyclesMap_id_comp` and the residual tower laws `residualNormImageTowerIncl_self`/
`_comp`, mirroring `residualChainsTermDiagram` one level up.  Residual analogue of
`cyclesDiagram`.

`@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are the
named `groupHomology.cycles`/`groupHomology.cyclesMap` (the functoriality fields are proofs). -/
-- blueprint.tex cf:universal-norms-lc (residual cycle varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[implicit_reducible]
noncomputable def residualCyclesDiagram (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := groupHomology.cycles (residualNormImageRep F V.property) n
  map {V W} f :=
    groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (residualNormImageTowerIncl F (leOfHom f) W.property) n
  map_id V := by
    rw [show residualNormImageTowerIncl F (leOfHom (𝟙 V)) V.property
          = 𝟙 (residualNormImageRep F V.property)
        from residualNormImageTowerIncl_self F V.property]
    rw [groupHomology.cyclesMap_id]
  map_comp {V₁ V₂ V₃} f g := by
    rw [show residualNormImageTowerIncl F (leOfHom (f ≫ g)) V₃.property
          = residualNormImageTowerIncl F (leOfHom f) V₂.property
              ≫ residualNormImageTowerIncl F (leOfHom g) V₃.property
        from (residualNormImageTowerIncl_comp F (leOfHom f) (leOfHom g) V₃.property).symm]
    rw [groupHomology.cyclesMap_id_comp]

omit [TotallyDisconnectedSpace G] in
/-- Definitional unfolding of the residual cycle diagram's transition map. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualCyclesDiagram_map (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (residualCyclesDiagram F U n).map f
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualNormImageTowerIncl F (leOfHom f) W.property) n :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- Naturality of the kernel inclusion `iCycles : Zₙ ↪ Cₙ` for the residual tower
transition maps.  This is `HomologicalComplex.cyclesMap_i`.  Residual analogue of
`cyclesDiagram_map_comp_iCycles`. -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
theorem residualCyclesDiagram_map_comp_iCycles (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (residualCyclesDiagram F U n).map f
        ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F W.property)).iCycles n
      = (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n
          ≫ (residualChainsTermDiagram F U n).map f := by
  rw [residualCyclesDiagram_map, residualChainsTermDiagram_map]
  exact HomologicalComplex.cyclesMap_i _ n

/-! ## The universal-norms cone on the residual cycle diagram -/

/-- The **cone over the residual cycle diagram from the universal-norms carrier**.
Apex `groupHomology.cycles (UN_U A) n`, leg at `V ≤ U` the induced map on cycles
`groupHomology.cyclesMap (𝟙) (residualUniversalNormsToNormImage F hlc V.2) n`.
Cone naturality is the compatibility square
`residualUniversalNormsToNormImage_comp_towerIncl` transported through
`cyclesMap_id_comp`.  Residual analogue of `cyclesCone`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility
-- Transparent wrapper (cone literal of known `groupHomology.cyclesMap` legs):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def residualCyclesCone (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) :
    Limits.Cone (residualCyclesDiagram F U n) where
  pt := groupHomology.cycles (layerUniversalNormsRep A U) n
  π :=
    { app := fun V =>
        groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.property) n
      naturality := fun V W f => by
        have e1 := groupHomology.cyclesMap_id_comp
          (residualUniversalNormsToNormImage F hlc V.property)
          (residualNormImageTowerIncl F (leOfHom f) W.property) n
        have e2 := residualUniversalNormsToNormImage_comp_towerIncl F hlc (leOfHom f) W.property
        refine (Category.id_comp _).trans ?_
        rw [residualCyclesDiagram_map]
        exact e2 ▸ e1 }

omit [TotallyDisconnectedSpace G] in
/-- Definitional unfolding of the residual cycle cone's leg (a `rfl`-lemma). -/
-- blueprint.tex cf:universal-norms-lc
theorem residualCyclesCone_app (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    (residualCyclesCone F hlc U n).π.app V
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.property) n :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- Naturality of `iCycles` for the universal-norms cone legs.  Residual analogue
of `cyclesCone_app_comp_iCycles`. -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
theorem residualCyclesCone_app_comp_iCycles (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ)
    (V : normImageHomIndex U) :
    (residualCyclesCone F hlc U n).π.app V
        ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n
      = (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n
          ≫ (residualChainsTermCone F hlc U n).π.app V :=
  HomologicalComplex.cyclesMap_i _ n

omit [TotallyDisconnectedSpace G] in
/-- Commutation of the differential with the residual chain-term cone legs (the
chain map `chainsMap` commutes with `d`, `HomologicalComplex.Hom.comm`).  Residual
analogue of `chainsTermCone_comm_d`. -/
-- blueprint.tex cf:universal-norms-lc (differential is a natural transformation)
theorem residualChainsTermCone_comm_d (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    (residualChainsTermCone F hlc U n).π.app V
        ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).d n
            ((ComplexShape.down ℕ).next n)
      = (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).d n
            ((ComplexShape.down ℕ).next n)
          ≫ (residualChainsTermCone F hlc U ((ComplexShape.down ℕ).next n)).π.app V :=
  -- Ascribe the codomain complex to `inhomogeneousChains (residualNormImageRep F V.2)`
  -- (not `res id …`) so that `.comm`'s type mentions the same differential as the
  -- goal and no heavy unification is triggered.
  (show groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)
        ⟶ groupHomology.inhomogeneousChains (residualNormImageRep F V.property)
      from groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
        (residualUniversalNormsToNormImage F hlc V.property)).comm n ((ComplexShape.down ℕ).next n)

/-! ## `groupHomology.cycles (UN_U A) n` is the residual limit -/

section
variable (F : FlexibleFamily A) (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G)
  [Finite (G ⧸ U.toSubgroup)] (n : ℕ)

/-- The degree of the target of the differential out of `Cₙ`: `m = n - 1`. -/
noncomputable abbrev residualCycM (n : ℕ) : ℕ := (ComplexShape.down ℕ).next n

/-- The residual chain-term cone (degree `n`) obtained from a cone `s` over the
residual cycle diagram by post-composing every leg with the kernel inclusion
`iCycles`.  Naturality is `residualCyclesDiagram_map_comp_iCycles`.  Residual
analogue of `cyclesToChainsCone`. -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
noncomputable def residualCyclesToChainsCone
    (s : Limits.Cone (residualCyclesDiagram F U n)) :
    Limits.Cone (residualChainsTermDiagram F U n) where
  pt := s.pt
  π :=
    { app := fun V => s.π.app V
        ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        have h := residualCyclesDiagram_map_comp_iCycles F U n f
        have hw := s.w f
        refine Eq.trans (congrArg (· ≫ (groupHomology.inhomogeneousChains
          (residualNormImageRep F W.property)).iCycles n) hw.symm) ?_
        refine Eq.trans (Category.assoc _ _ _) ?_
        refine Eq.trans (congrArg (s.π.app V ≫ ·) h) ?_
        exact (Category.assoc _ _ _).symm }

/-- The chain-level lift `ℓ : s.pt ⟶ Cₙ(UN)` of the cone
`residualCyclesToChainsCone s` through the degree-`n` residual chain-term limit
`residualChainsTermConeIsLimit`.  Residual analogue of `cyclesChainLift`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualCyclesChainLift
    (s : Limits.Cone (residualCyclesDiagram F U n)) :
    s.pt ⟶ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).X n :=
  (residualChainsTermConeIsLimit F hlc U n).lift (residualCyclesToChainsCone F U n s)

omit [TotallyDisconnectedSpace G] in
/-- The defining property of `residualCyclesChainLift`: its composite with the
degree-`n` chain-term leg at `V` is `s.π.app V ≫ iCycles`.  Residual analogue of
`cyclesChainLift_fac`. -/
-- blueprint.tex cf:universal-norms-lc
theorem residualCyclesChainLift_fac (s : Limits.Cone (residualCyclesDiagram F U n))
    (V : normImageHomIndex U) :
    residualCyclesChainLift F hlc U n s ≫ (residualChainsTermCone F hlc U n).π.app V
      = s.π.app V
          ≫ (groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n :=
  (residualChainsTermConeIsLimit F hlc U n).fac (residualCyclesToChainsCone F U n s) V

omit [TotallyDisconnectedSpace G] in
/-- `residualCyclesChainLift s` lands in the cycles: its composite with the
differential `d : Cₙ ⟶ Cₘ` is zero.  Residual analogue of `cyclesChainLift_comp_d`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem residualCyclesChainLift_comp_d (s : Limits.Cone (residualCyclesDiagram F U n)) :
    residualCyclesChainLift F hlc U n s
        ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).d n
            (residualCycM n)
      = 0 := by
  refine (residualChainsTermConeIsLimit F hlc U (residualCycM n)).hom_ext (fun V => ?_)
  refine Eq.trans ?_ (Limits.zero_comp).symm
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (residualCyclesChainLift F hlc U n s ≫ ·)
    (residualChainsTermCone_comm_d F hlc U n V).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ (groupHomology.inhomogeneousChains
    (residualNormImageRep F V.property)).d n (residualCycM n))
    (residualCyclesChainLift_fac F hlc U n s V)) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (s.π.app V ≫ ·)
    (HomologicalComplex.iCycles_d _ n (residualCycM n))) ?_
  exact Limits.comp_zero

/-- The lift of a cone `s` over the residual cycle diagram into the apex
`groupHomology.cycles (UN_U A) n`: corestrict `residualCyclesChainLift s` through
`HomologicalComplex.liftCycles`.  Residual analogue of `cyclesLift`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def residualCyclesLift (s : Limits.Cone (residualCyclesDiagram F U n)) :
    s.pt ⟶ groupHomology.cycles (layerUniversalNormsRep A U) n :=
  (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).liftCycles
    (residualCyclesChainLift F hlc U n s) (residualCycM n) rfl
    (residualCyclesChainLift_comp_d F hlc U n s)

omit [TotallyDisconnectedSpace G] in
@[reassoc]
theorem residualCyclesLift_iCycles (s : Limits.Cone (residualCyclesDiagram F U n)) :
    residualCyclesLift F hlc U n s
        ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n
      = residualCyclesChainLift F hlc U n s :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- **The residual cycle functor commutes with the coefficient limit**
(`\label{cf:universal-norms-lc}`; `\label{cf:flexibility}`, varprojlim exactness
on compact groups, `i ≤ -2`).  For `G ⧸ U` finite and any degree `n`, the apex
`groupHomology.cycles (UN_U A) n` with the cone `residualCyclesCone` is the
categorical **limit** of the residual cycle tower
`V ↦ groupHomology.cycles (N_{U/V} A(V)) n`.

`Zₙ = ker (d : Cₙ ⟶ Cₘ)` is a kernel (a limit), and limits commute with limits:
the differential `d` is a natural transformation between the residual chain-term
diagrams at degrees `n` and `m`, both of which are limits
(`residualChainsTermConeIsLimit`), so the kernel of the induced map on the limit
apexes is again a limit.  The lift is built by corestricting the degree-`n`
residual chain-term lift into the cycles (`residualCyclesLift`); `fac`/`uniq`
cancel the mono `iCycles` and reduce to the chain-term limit's universal
property.  Residual analogue of `cyclesConeIsLimit`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def residualCyclesConeIsLimit :
    Limits.IsLimit (residualCyclesCone F hlc U n) where
  lift s := residualCyclesLift F hlc U n s
  fac s V := by
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (residualNormImageRep F V.property)).iCycles n)).1 ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (residualCyclesLift F hlc U n s ≫ ·)
      (residualCyclesCone_app_comp_iCycles F hlc U n V)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ (residualChainsTermCone F hlc U n).π.app V)
      (residualCyclesLift_iCycles F hlc U n s)) ?_
    exact residualCyclesChainLift_fac F hlc U n s V
  uniq s g hg := by
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)).1 ?_
    have hcond : ∀ V : normImageHomIndex U,
        (g ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)
            ≫ (residualChainsTermCone F hlc U n).π.app V
          = (residualCyclesToChainsCone F U n s).π.app V := by
      intro V
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg (g ≫ ·)
        (residualCyclesCone_app_comp_iCycles F hlc U n V).symm) ?_
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      exact congrArg (· ≫ (groupHomology.inhomogeneousChains
        (residualNormImageRep F V.property)).iCycles n) (hg V)
    exact ((residualChainsTermConeIsLimit F hlc U n).uniq (residualCyclesToChainsCone F U n s)
      (g ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)
      hcond).trans (residualCyclesLift_iCycles F hlc U n s).symm

end

end ClassFieldTheory
