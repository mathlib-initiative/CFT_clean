/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageChainsTermLimit


/-!
# Part 9: the cycle (`ker d`) functor commutes with the coefficient limit

Building on the chain-term limit identification `chainsTermConeIsLimit`
(`NormImageChainsTermLimit.lean`) — for `G ⧸ U` finite and any degree `j`, the
degree-`j` inhomogeneous chain term of `layerUniversalNormsRep A U = UN_U A` is
the categorical limit of the tower `V ↦ (inhomogeneousChains (N_{U/V} A^V)).X j`
— this module shows the same for the **cycle** objects
`Zₙ = groupHomology.cycles = ker (d : Cₙ ⟶ Cₙ₋₁)`.

The point (limits commute with limits): `Zₙ A = (inhomogeneousChains A).cycles n`
is a *kernel* — a limit — namely the kernel of the differential
`d : Cₙ ⟶ Cₘ` (`m = (ComplexShape.down ℕ).next n`).  The differential is a natural
transformation between the chain-term diagrams at degrees `n` and `m`
(`chainsMap` is a chain map, so it commutes with `d` — `HomologicalComplex.Hom.comm`),
and both of those diagrams are limits (`chainsTermConeIsLimit` at `n` and `m`).
Hence the kernel of the induced map on the limit apexes is again a limit.

Concretely the lift of a cone `s` over the cycle diagram is built by
corestricting the degree-`n` chain-term lift into the cycles: post-compose the
legs of `s` with the mono `iCycles`, lift through `chainsTermConeIsLimit U n` to a
map `ℓ : s.pt ⟶ Cₙ(UN)`, check `ℓ ≫ d = 0` (each degree-`m` chain-term leg kills
it, and those legs are jointly mono because degree `m` is a limit), then take
`liftCycles ℓ`.  `fac`/`uniq` cancel the mono `iCycles` and reduce to the
chain-term limit's universal property.

## Contents

* `cyclesDiagram U n` — the `ModuleCat k`-valued cofiltered cycle diagram
  `V ↦ groupHomology.cycles (layerNormImageRep V.2) n`, transitions `cyclesMap`.
* `cyclesCone U n`, `cyclesConeIsLimit U n` — the universal-norms cone on the
  cycle diagram (apex `groupHomology.cycles (UN_U A) n`) and the `IsLimit` witness.

## Reuse

`chainsTermDiagram`, `chainsTermCone`, `chainsTermConeIsLimit`
(`NormImageChainsTermLimit.lean`); `groupHomology.cycles`,
`groupHomology.cyclesMap`, `cyclesMap_id`, `cyclesMap_id_comp`;
`HomologicalComplex.iCycles`, `cyclesMap_i`, `liftCycles`, `liftCycles_i`,
`iCycles_d`, `Mono (iCycles)`; `HomologicalComplex.Hom.comm`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The cycle cofiltered diagram -/

/-- The **cycle cofiltered diagram** in degree `n`:
`F : {V // V ≤ U} ⥤ ModuleCat k`, sending
`V ↦ groupHomology.cycles (N_{U/V} A^V) n = (inhomogeneousChains (N_{U/V} A^V)).cycles n`
and a morphism `V ⟶ W` (`V ≤ W`) to the induced map on cycles
`groupHomology.cyclesMap (𝟙 (G ⧸ U)) (layerNormImageTowerIncl …) n` of the
norm-image tower inclusion.  Functoriality is `cyclesMap_id`/`cyclesMap_id_comp`
and the tower laws `layerNormImageTowerIncl_self`/`_comp`, mirroring
`chainsTermDiagram` one level up.

`@[implicit_reducible]`: a transparent wrapper — a `Functor` literal whose `obj`/`map` are the
named `groupHomology.cycles`/`groupHomology.cyclesMap` (the functoriality fields are proofs). -/
-- blueprint.tex cf:universal-norms-lc (cycle varprojlim tower)
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
@[implicit_reducible]
noncomputable def cyclesDiagram (U : OpenNormalSubgroup G) (n : ℕ) :
    normImageHomIndex U ⥤ ModuleCat.{u} k where
  obj V := groupHomology.cycles (layerNormImageRep (A := A) V.property) n
  map {V W} f :=
    groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n
  map_id V := by
    rw [show layerNormImageTowerIncl (A := A) (leOfHom (𝟙 V)) V.property
          = 𝟙 (layerNormImageRep (A := A) V.property)
        from layerNormImageTowerIncl_self V.property]
    rw [groupHomology.cyclesMap_id]
  map_comp {V₁ V₂ V₃} f g := by
    rw [show layerNormImageTowerIncl (A := A) (leOfHom (f ≫ g)) V₃.property
          = layerNormImageTowerIncl (A := A) (leOfHom f) V₂.property
              ≫ layerNormImageTowerIncl (A := A) (leOfHom g) V₃.property
        from (layerNormImageTowerIncl_comp (A := A) (leOfHom f) (leOfHom g) V₃.property).symm]
    rw [groupHomology.cyclesMap_id_comp]

/-- Definitional unfolding of the cycle diagram's transition map (a `rfl`-lemma). -/
-- blueprint.tex cf:universal-norms-lc
theorem cyclesDiagram_map (U : OpenNormalSubgroup G) (n : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (cyclesDiagram (A := A) U n).map f
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n :=
  rfl

/-- Naturality of the kernel inclusion `iCycles : Zₙ ↪ Cₙ` for the tower
transition maps: `(cyclesDiagram).map f ≫ iCycles_W = iCycles_V ≫ (chainsTermDiagram).map f`.
This is `HomologicalComplex.cyclesMap_i` (the chain map `chainsMap` underlying
both `cyclesMap` and the chain-term transition). -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
theorem cyclesDiagram_map_comp_iCycles (U : OpenNormalSubgroup G) (n : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    (cyclesDiagram (A := A) U n).map f
        ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) W.property)).iCycles n
      = (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n
          ≫ (chainsTermDiagram (A := A) U n).map f := by
  rw [cyclesDiagram_map, chainsTermDiagram_map]
  exact HomologicalComplex.cyclesMap_i _ n

/-! ## The universal-norms cone on the cycle diagram -/

/-- The **cone over the cycle diagram from the universal-norms carrier**.
Apex `groupHomology.cycles (UN_U A) n`, leg at `V ≤ U` the induced map on cycles
`groupHomology.cyclesMap (𝟙) (layerUniversalNormsToNormImage V.2) n`.  Cone
naturality is the compatibility square `layerUniversalNormsToNormImage_comp_towerIncl`
transported through `cyclesMap_id_comp`. -/
-- blueprint.tex cf:universal-norms-lc
-- Transparent wrapper (cone literal of known `groupHomology.cyclesMap` legs):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def cyclesCone (U : OpenNormalSubgroup G) (n : ℕ) :
    Limits.Cone (cyclesDiagram (A := A) U n) where
  pt := groupHomology.cycles (layerUniversalNormsRep A U) n
  π :=
    { app := fun V =>
        groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.property) n
      naturality := fun V W f => by
        have e2 : layerUniversalNormsToNormImage (A := A) V.property
              ≫ layerNormImageTowerIncl (A := A) (leOfHom f) W.property
            = layerUniversalNormsToNormImage (A := A) W.property := Rep.hom_ext (by ext x; rfl)
        have e1 := groupHomology.cyclesMap_id_comp
          (layerUniversalNormsToNormImage (A := A) V.property)
          (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n
        refine (Category.id_comp _).trans ?_
        rw [cyclesDiagram_map]
        exact e2 ▸ e1 }

/-- Definitional unfolding of the cycle cone's leg (a `rfl`-lemma). -/
-- blueprint.tex cf:universal-norms-lc
theorem cyclesCone_app (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    (cyclesCone (A := A) U n).π.app V
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.property) n :=
  rfl

/-- Naturality of `iCycles` for the universal-norms cone legs:
`(cyclesCone).π.app V ≫ iCycles_V = iCycles_UN ≫ chainsTermCone.π.app V`. -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
theorem cyclesCone_app_comp_iCycles (U : OpenNormalSubgroup G) (n : ℕ)
    (V : normImageHomIndex U) :
    (cyclesCone (A := A) U n).π.app V
        ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n
      = (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n
          ≫ (chainsTermCone (A := A) U n).π.app V :=
  HomologicalComplex.cyclesMap_i _ n

/-- Commutation of the differential with the chain-term cone legs (the chain map
`chainsMap` commutes with `d`, `HomologicalComplex.Hom.comm`):
`chainsTermCone.π.app V ≫ d(N_V) = d(UN) ≫ chainsTermCone.π.app V`. -/
-- blueprint.tex cf:universal-norms-lc (differential is a natural transformation)
theorem chainsTermCone_comm_d (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    (chainsTermCone (A := A) U n).π.app V
        ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).d n
            ((ComplexShape.down ℕ).next n)
      = (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).d n
            ((ComplexShape.down ℕ).next n)
          ≫ (chainsTermCone (A := A) U ((ComplexShape.down ℕ).next n)).π.app V :=
  -- Ascribe the codomain complex to `inhomogeneousChains (layerNormImageRep V.2)`
  -- (not `res id …`) so that `.comm`'s type mentions the same differential as the
  -- goal and no `whnf (res id (heavy def))` unification is triggered.
  (show groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)
        ⟶ groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)
      from groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
        (layerUniversalNormsToNormImage (A := A) V.property)).comm n ((ComplexShape.down ℕ).next n)

/-! ## `groupHomology.cycles (UN_U A) n` is the limit -/

section
variable (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] (n : ℕ)

/-- The degree of the target of the differential out of `Cₙ` in the chain complex
`inhomogeneousChains` (a `ChainComplex`, `ComplexShape.down ℕ`): `m = n - 1`
(and `m = 0` for `n = 0`). -/
noncomputable abbrev cycM (n : ℕ) : ℕ := (ComplexShape.down ℕ).next n

/-- The chain-term cone (degree `n`) obtained from a cone `s` over the cycle
diagram by post-composing every leg with the kernel inclusion `iCycles`
(`s.π.app V : s.pt ⟶ Zₙ(N_V)` becomes `s.pt ⟶ Cₙ(N_V)`).  Naturality is
`cyclesDiagram_map_comp_iCycles`. -/
-- blueprint.tex cf:universal-norms-lc (kernel inclusion Zₙ ↪ Cₙ is natural)
noncomputable def cyclesToChainsCone (s : Limits.Cone (cyclesDiagram (A := A) U n)) :
    Limits.Cone (chainsTermDiagram (A := A) U n) where
  pt := s.pt
  π :=
    { app := fun V => s.π.app V
        ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n
      naturality := fun V W f => by
        refine (Category.id_comp _).trans ?_
        have h := cyclesDiagram_map_comp_iCycles (A := A) U n f
        have hw := s.w f
        refine Eq.trans (congrArg (· ≫ (groupHomology.inhomogeneousChains
          (layerNormImageRep (A := A) W.property)).iCycles n) hw.symm) ?_
        refine Eq.trans (Category.assoc _ _ _) ?_
        refine Eq.trans (congrArg (s.π.app V ≫ ·) h) ?_
        exact (Category.assoc _ _ _).symm }

/-- The chain-level lift `ℓ : s.pt ⟶ Cₙ(UN)` of the cone `cyclesToChainsCone s`
through the degree-`n` chain-term limit `chainsTermConeIsLimit`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def cyclesChainLift (s : Limits.Cone (cyclesDiagram (A := A) U n)) :
    s.pt ⟶ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).X n :=
  (chainsTermConeIsLimit (A := A) U n).lift (cyclesToChainsCone (A := A) U n s)

/-- The defining property of `cyclesChainLift`: its composite with the degree-`n`
chain-term leg at `V` is `s.π.app V ≫ iCycles`. -/
-- blueprint.tex cf:universal-norms-lc
theorem cyclesChainLift_fac (s : Limits.Cone (cyclesDiagram (A := A) U n))
    (V : normImageHomIndex U) :
    cyclesChainLift (A := A) U n s ≫ (chainsTermCone (A := A) U n).π.app V
      = s.π.app V
          ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n :=
  (chainsTermConeIsLimit (A := A) U n).fac (cyclesToChainsCone (A := A) U n s) V

/-- `cyclesChainLift s` lands in the cycles: its composite with the differential
`d : Cₙ ⟶ Cₘ` is zero.  Each degree-`m` chain-term leg kills it (chain-map
commutation `Hom.comm` plus `iCycles_d`), and those legs are jointly mono because
degree `m` is a limit (`chainsTermConeIsLimit U m`). -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem cyclesChainLift_comp_d (s : Limits.Cone (cyclesDiagram (A := A) U n)) :
    cyclesChainLift (A := A) U n s
        ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).d n (cycM n)
      = 0 := by
  refine (chainsTermConeIsLimit (A := A) U (cycM n)).hom_ext (fun V => ?_)
  refine Eq.trans ?_ (Limits.zero_comp).symm
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (cyclesChainLift (A := A) U n s ≫ ·)
    (chainsTermCone_comm_d (A := A) U n V).symm) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ (groupHomology.inhomogeneousChains
    (layerNormImageRep (A := A) V.property)).d n (cycM n)) (cyclesChainLift_fac (A := A) U n s V))
        ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (s.π.app V ≫ ·)
    (HomologicalComplex.iCycles_d _ n (cycM n))) ?_
  exact Limits.comp_zero

/-- The lift of a cone `s` over the cycle diagram into the apex
`groupHomology.cycles (UN_U A) n`: corestrict `cyclesChainLift s` (which lands in
`ker d` by `cyclesChainLift_comp_d`) through `HomologicalComplex.liftCycles`. -/
-- blueprint.tex cf:universal-norms-lc
noncomputable def cyclesLift (s : Limits.Cone (cyclesDiagram (A := A) U n)) :
    s.pt ⟶ groupHomology.cycles (layerUniversalNormsRep A U) n :=
  (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).liftCycles
    (cyclesChainLift (A := A) U n s) (cycM n) rfl (cyclesChainLift_comp_d (A := A) U n s)

@[reassoc]
theorem cyclesLift_iCycles (s : Limits.Cone (cyclesDiagram (A := A) U n)) :
    cyclesLift (A := A) U n s
        ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n
      = cyclesChainLift (A := A) U n s :=
  HomologicalComplex.liftCycles_i _ _ _ _ _

/-- **The cycle functor commutes with the coefficient limit**
(`\label{cf:universal-norms-lc}`; `\label{cf:flexibility}`, varprojlim exactness
on compact groups, `i ≤ -2`).  For `G ⧸ U` finite and any degree `n`, the apex
`groupHomology.cycles (UN_U A) n` with the cone `cyclesCone` is the categorical
**limit** of the cycle tower `V ↦ groupHomology.cycles (N_{U/V} A^V) n`.

`Zₙ = ker (d : Cₙ ⟶ Cₘ)` is a kernel (a limit), and limits commute with limits:
the differential `d` is a natural transformation between the chain-term diagrams
at degrees `n` and `m`, both of which are limits (`chainsTermConeIsLimit`), so the
kernel of the induced map on the limit apexes is again a limit.  The lift is
built by corestricting the degree-`n` chain-term lift into the cycles
(`cyclesLift`); `fac`/`uniq` cancel the mono `iCycles` and reduce to the
chain-term limit's universal property. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def cyclesConeIsLimit :
    Limits.IsLimit (cyclesCone (A := A) U n) where
  lift s := cyclesLift (A := A) U n s
  fac s V := by
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).iCycles n)).1 ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (cyclesLift (A := A) U n s ≫ ·)
      (cyclesCone_app_comp_iCycles (A := A) U n V)) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ (chainsTermCone (A := A) U n).π.app V)
      (cyclesLift_iCycles (A := A) U n s)) ?_
    exact cyclesChainLift_fac (A := A) U n s V
  uniq s g hg := by
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)).1 ?_
    have hcond : ∀ V : normImageHomIndex U,
        (g ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)
            ≫ (chainsTermCone (A := A) U n).π.app V
          = (cyclesToChainsCone (A := A) U n s).π.app V := by
      intro V
      refine Eq.trans (Category.assoc _ _ _) ?_
      refine Eq.trans (congrArg (g ≫ ·)
        (cyclesCone_app_comp_iCycles (A := A) U n V).symm) ?_
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      exact congrArg (· ≫ (groupHomology.inhomogeneousChains
        (layerNormImageRep (A := A) V.property)).iCycles n) (hg V)
    exact ((chainsTermConeIsLimit (A := A) U n).uniq (cyclesToChainsCone (A := A) U n s)
      (g ≫ (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).iCycles n)
      hcond).trans (cyclesLift_iCycles (A := A) U n s).symm

end

end ClassFieldTheory

