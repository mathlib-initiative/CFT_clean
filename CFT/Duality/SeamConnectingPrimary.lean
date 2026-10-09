/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.GeneralBijectivityPosPrimary
import CFT.ProfiniteCohomology.TateLES

/-!
# Seam-crossing `p`-primary connecting infrastructure (`dual-5-3-1-1-1-3-1-pre1`)

The lower connecting rung `ladderMapG2One` (task `dual-5-3-1-1-1-3-1`) of the
`i = 1` seam `p`-primary five-lemma ladder is the `ℚ/ℤ`-dual of the `A`-side
connecting map of the presentation `0 → R → F → A → 0` **crossing the seam**
`Ĥ⁰ → Ĥ¹`, i.e. the seam boundary

    `tateProfiniteδSeam S hS U₀ … : tateProfinite S.X₃ 0 ⟶ tateProfinite S.X₁ 1`

(`CFT/ProfiniteCohomology/TateLES.lean`, degree `0 → 1`).  This joins a
**profinite** source `Ĥ⁰(A'')` (target degree `0`, `p`-part
`abelianProfinitePSylow`) to a **discrete torsion** target `Ĥ¹(A')` (target
degree `1`, `p`-part `AddCommGroup.primaryComponent`).

The both-profinite lower connecting infrastructure `pSylowComapConnectingCtsMap`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`, consumed by the pos analog
`ladderMapG2Pos`) requires `n ≤ -1`, `m = n + 1 ≤ 0` and is built from the
`ProfiniteGrp` continuity witness `continuous_tateProfiniteδNeg`.  The seam δ
crosses into the discrete positive range and has no `ProfiniteGrp` incarnation of
its own; instead it factors through the **continuous** profinite limit projection
into a **finite** (discrete) degree-`0` layer, followed by the discrete-valued
finite-layer boundary.  This module supplies the mixed profinite/discrete seam
analog:

* **`tateProfiniteδSeam_map_mem_primaryComponent`** — the seam analog of
  `map_mem_pSylow`: the seam δ carries the profinite `p`-Sylow subgroup
  `abelianProfinitePSylow p (Ĥ⁰(A''))` into the discrete `p`-primary component
  `AddCommGroup.primaryComponent (Ĥ¹(A')) p`.  This is the seam `p`-primary
  membership crux (the profinite-cohomology analog of
  `CFT.ClassFormations.tateδ0_pSylow_mem_primaryComponent`); its proof is deferred
  to `dual-5-3-1-1-1-3-1-pre1-1`.
* **`seamPSylowComapCtsMap`** — the continuous additive map `φ` from the
  `abelianProfinitePSylow`-comap subgroup of `Ĥ⁰(A'')` (through a
  projection-compatible profinite incarnation `eTgt₃`, matching the
  `thetaGeTwoPrimaryMap` codomain at target degree `0`) to the discrete
  `p`-primary component `AddCommGroup.primaryComponent (TateDisc A' 1) p` (matching
  the `thetaOnePrimaryMap` codomain at target degree `1`), realising the restricted
  seam δ.  Its `ℚ/ℤ`-dual is taken by `ContinuousAddMonoidHom.compLeft QModZd`,
  which is exactly the shape `ladderMapG2One` reads off.

Reuses the shared `p`-Sylow comap infrastructure and the seam δ
`tateProfiniteδSeam` rather than re-deriving the finite-layer boundary.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology Rep CFT.Foundations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The seam `p`-primary membership crux** (`profinite-cohom:tate-les`, seam
`i = 0`; `dual:abstract`(ii) Step 3, `i = 1` seam lower connecting rung).  The
integral seam connecting map `tateProfiniteδSeam : Ĥ⁰(G,A'') ⟶ Ĥ¹(G,A')` carries
the **profinite** `p`-Sylow subgroup `abelianProfinitePSylow p (Ĥ⁰(G,A''))` into
the **discrete** `p`-primary component `AddCommGroup.primaryComponent (Ĥ¹(G,A')) p`.

This is the seam analog of `map_mem_pSylow` (`CFT/ClassFormations/ProfinitePSylowMap.lean`)
and the profinite-cohomology mirror of the class-formations concrete crux
`tateδ0_pSylow_mem_primaryComponent` (`CFT/ClassFormations/TateDeltaZeroPSylow.lean`):
lift `x` to a finite layer where profinite `p`-divisibility upgrades to genuine
`p`-power torsion, so `δ(x)` lands in a finite group and is `p`-primary.  Proof
deferred to `dual-5-3-1-1-1-3-1-pre1-1`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, δ : Ĥ⁰ → H¹)
-- blueprint.tex dual:abstract (ii) Step 3 (p-primary five lemma, i = 1 seam; lower connecting rung)
theorem tateProfiniteδSeam_map_mem_primaryComponent (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    {x : ↥(tateProfinite S.X₃ 0)}
    (hx : x ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) :
    (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x
      ∈ AddCommGroup.primaryComponent (↥(tateProfinite S.X₁ 1)) p := by
  -- The seam δ factors as `π ≫ rest`, where `π = tateProfiniteπ S.X₃ 0 le_rfl U₀`
  -- projects into the **finite** degree-`0` layer `Ĥ⁰(G/U₀, X₃^{U₀})` and
  -- `rest = tateδ ≫ iso ≫ ι ≫ eqToHom` is the discrete-valued finite-layer
  -- boundary composite (see `tateProfiniteδSeam` in
  -- `CFT/ProfiniteCohomology/TateLES.lean`).  Mirrors
  -- `CFT.ClassFormations.tateδ0_pSylow_mem_primaryComponent`.
  set rest := TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
      ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
      ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
      ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm with hrest
  have key : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x
      = rest.hom ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom x) := rfl
  rw [key]
  -- `π` is additive, so it carries the profinite `p`-Sylow of the source into the
  -- profinite `p`-Sylow of the **finite** layer group.
  have hπ := map_mem_abelianProfinitePSylow
    (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom p hx
  -- On a finite abelian group `abelianProfinitePSylow` coincides with the discrete
  -- `p`-primary component (`abelianProfinitePSylow_eq_primaryComponent`): profinite
  -- `p`-divisibility upgrades to genuine `p`-power torsion.
  have : Finite ((_root_.tateCohomologyFunctor 0).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
    finite_tateProfiniteLayer S.X₃ U₀ 0
  rw [abelianProfinitePSylow_eq_primaryComponent hp] at hπ
  -- The remaining finite-layer boundary composite `rest` is additive, so it carries
  -- the `p`-primary component into the `p`-primary component of `Ĥ¹(G, A')`.
  exact map_mem_primaryComponent rest.hom.toAddMonoidHom p hπ

/-- **The restricted continuous seam connecting map `φ` on the mixed
profinite/discrete `p`-parts** (`dual:abstract`(ii) Step 3, `i = 1` seam lower
connecting rung).  The restriction of the integral seam connecting map
`tateProfiniteδSeam` to the profinite `p`-Sylow comap subgroup of the source
`Ĥ⁰(G,A'')` (read through a projection-compatible incarnation `eTgt₃`, matching the
`thetaGeTwoPrimaryMap` codomain at target degree `0`), landing in the discrete
`p`-primary component `AddCommGroup.primaryComponent (TateDisc A' 1) p` of the
target `Ĥ¹(G,A')` (matching the `thetaOnePrimaryMap` codomain at target degree
`1`), well defined by the seam membership crux
`tateProfiniteδSeam_map_mem_primaryComponent`.

Continuity is by the same factorisation as `thetaGeTwo_value_continuous`
(`CFT/Duality/TopologicalDual.lean`): the seam δ factors through the **continuous**
profinite limit projection `limit.π D₃ U₀` into the **finite** (discrete)
degree-`0` layer `Ĥ⁰(G/U₀, A''^{U₀})`, followed by the remaining finite-layer
boundary — a map out of a discrete space is continuous.  Its `ℚ/ℤ`-dual is taken
by `ContinuousAddMonoidHom.compLeft QModZd`, yielding the lower connecting rung
`ladderMapG2One`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, δ : Ĥ⁰ → H¹)
-- blueprint.tex dual:abstract (ii) Step 3
--   (restricted continuous seam A-side connecting map on p-parts)
noncomputable def seamPSylowComapCtsMap (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂]
    [Module.Finite ℤ S.X₃] (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₃ 0))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp)
              U a) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgt₃.toAddMonoidHom)
      →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) :=
  ⟨((((TateDisc.equiv S.X₁ 1).symm.toAddMonoidHom.comp
        ((tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom.comp
          eTgt₃.toAddMonoidHom)).comp
      ((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap
        eTgt₃.toAddMonoidHom).subtype).codRestrict
      (AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)
      (fun y =>
        tateProfiniteδSeam_map_mem_primaryComponent S hS U₀ h₁ h₂ h₃ p hp
          (AddSubgroup.mem_comap.mp y.2))),
    by
      apply Continuous.subtype_mk
      change Continuous (fun y : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap
          eTgt₃.toAddMonoidHom) =>
        (TateDisc.equiv S.X₁ 1).symm ((tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom (eTgt₃ (y : _))))
      set D₃ := tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙
        forget₂ FiniteGrp ProfiniteGrp with hD₃
      have hfin : Finite ↥(D₃.obj U₀) :=
        (finite_tateProfiniteLayer S.X₃ U₀ 0 :
          Finite ↥((_root_.tateCohomologyFunctor 0).obj
            (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))))
      have hdisc : DiscreteTopology ↥(D₃.obj U₀) := Finite.instDiscreteTopology
      set rest := TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
          ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
          ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
          ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm with hrest
      have hfun : (fun y : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap
              eTgt₃.toAddMonoidHom) =>
            (TateDisc.equiv S.X₁ 1).symm
              ((tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom (eTgt₃ (y : _))))
          = (fun z : ↥(D₃.obj U₀) => (TateDisc.equiv S.X₁ 1).symm (rest.hom z))
            ∘ (fun y : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap
                eTgt₃.toAddMonoidHom) => (limit.π D₃ U₀)
                  (Additive.toMul
                    (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))) := by
        funext y
        simp only [Function.comp_apply]
        congr 1
        have key : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom (eTgt₃ (y : _))
            = rest.hom ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom (eTgt₃ (y : _))) := rfl
        rw [key]
        congr 1
        exact hTgtπ₃ U₀
          (Additive.toMul (y : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))
      rw [hfun]
      exact continuous_of_discreteTopology.comp
        ((ProfiniteGrp.Hom.hom (limit.π D₃ U₀)).continuous.comp
          (continuous_toMul.comp continuous_subtype_val))⟩

end CFT.Duality
