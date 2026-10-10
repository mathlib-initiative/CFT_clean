/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageChainCycleCompact

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Part 9: injectivity of the norm-image homology comparison into the limit

This module discharges the kernel-side Mittag-Leffler (`R¹lim = 0`, `i ≤ -2`)
content of `\label{cf:flexibility}` in the general degree `n ≥ 1`: the comparison
map

  `layerUniversalNormsToLimit U n : Hₙ(G/U, UN_U A) ⟶ lim_V Hₙ(G/U, N_{U/V} A^V)`

is injective for `A` level-compact.

## Route (the assembly)

The proof combines three ingredients, all previously landed:

* the two **limit identifications** of the universal-norms carrier:
  `chainsTermConeIsLimit U (n+1)` (chain term `Cₙ₊₁(UN)` is the limit of the
  chain-term tower) and `cyclesConeIsLimit U n` (cycle term `Zₙ(UN)` is the
  limit of the cycle tower), giving isos `iX`, `iZ` to the categorical limits;
* the **short complex of cofiltered diagrams** `Cₙ₊₁ → Zₙ → Hₙ`
  (`normImageShortComplexDiagram`) with per-layer middle exactness
  (`normImageLayerShortComplex_exact`) and the two cone-alignment squares
  (`toCycles_cyclesCone_comm`, `homologyπ_layerUniversalNormsCone_comm`);
* the **compact cofiltered-limit exactness tool**
  `ContinuousCohomology.shortComplex_limit_exact_of_compact`, fed the
  chain/cycle-level compact-Hausdorff/continuity data
  (`NormImageChainCycleCompact.lean`).

The tool yields middle exactness of the *limit* short complex
`ShortComplex.mk (limMap α) (limMap β) …`.  Under the isos `iX`, `iZ` the maps
`limMap α`, `limMap β` are conjugate to `toCycles(UN)`, `homologyπ(UN)`; a short
diagram chase (`homologyπ` is epi, `toCycles ≫ homologyπ = 0`) then upgrades
middle exactness into injectivity of the comparison map.

## Reuse

`layerUniversalNormsToLimit`, `layerUniversalNormsCone`, `normImageHomologyDiagram`
(`NormImageHomologyFibreSystem.lean`); `chainsTermConeIsLimit`,
`cyclesConeIsLimit`, `chainsTermCone`, `cyclesCone`
(`NormImageChainsTermLimit.lean`, `NormImageCyclesLimit.lean`);
`normImageToCyclesTrans`, `normImageHomologyπTrans`,
`normImageLayerShortComplex_exact`, `toCycles_cyclesCone_comm`,
`homologyπ_layerUniversalNormsCone_comm` (`NormImageShortComplexDiagram.lean`);
the six compact/continuity data of `NormImageChainCycleCompact.lean`;
`ContinuousCohomology.shortComplex_limit_exact_of_compact`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Injectivity of a comparison map from middle exactness** (a diagram chase).
Given `t ≫ p = 0` with `p` surjective, a map `eX` onto `X'`, an injective `eZ`, the
squares `t ≫ eZ = eX ≫ a` and `p ≫ c = eZ ≫ b`, and `ker b ⊆ range a`, the map `c` is
injective: `c (p z) = 0` puts `eZ z` in `ker b = range a`, so `z` is a `t`-image and
`p z = 0`. -/
theorem injective_of_comm_of_exact {X Z H X' Z' L : ModuleCat.{u} k}
    {t : X ⟶ Z} {p : Z ⟶ H} {c : H ⟶ L} {a : X' ⟶ Z'} {b : Z' ⟶ L} {eX : X ⟶ X'}
    {eZ : Z ⟶ Z'} (htp : t ≫ p = 0) (hp : Function.Surjective p.hom)
    (heX : Function.Surjective eX.hom) (heZ : Function.Injective eZ.hom)
    (hα : t ≫ eZ = eX ≫ a) (hβ : p ≫ c = eZ ≫ b)
    (hex : ∀ z, b.hom z = 0 → ∃ y, a.hom y = z) : Function.Injective c.hom := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  obtain ⟨z, rfl⟩ := hp h
  have hb := congrArg (fun m => m.hom z) hβ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hh] at hb
  obtain ⟨y, hy⟩ := hex (eZ.hom z) hb.symm
  obtain ⟨w, rfl⟩ := heX y
  have ha := congrArg (fun m => m.hom w) hα
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hy] at ha
  rw [← heZ ha]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    using congrArg (fun m => m.hom w) htp

/-- **Injectivity of the comparison map into the limit** (`\label{cf:flexibility}`,
injective half / `R¹lim = 0`, `i ≤ -2`; `\label{cf:universal-norms-lc}`).  For `A`
level-compact, fixed `U : OpenNormalSubgroup G` and `n ≥ 1`, the comparison map
`layerUniversalNormsToLimit U n : Hₙ(G/U, UN_U A) ⟶ lim_V Hₙ(G/U, N_{U/V} A^V)`
has injective underlying linear map.

This is the genuine Mittag-Leffler content: since `UN_U A = ⋂_V N_{U/V} A^V` is the
inverse limit of the decreasing coefficient tower and inhomogeneous chains/cycles
commute with limits of coefficient modules (`chainsTermConeIsLimit`,
`cyclesConeIsLimit`), injectivity of the comparison reduces to exactness at the
middle of the limit short complex of `ModuleCat k`-valued diagrams
`Cₙ₊₁ → Zₙ → Hₙ`, which is `shortComplex_limit_exact_of_compact`, whose compact
Hausdorff carrier / continuous-transition hypotheses are the chain/cycle-level
data of `NormImageChainCycleCompact.lean`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- Proof length (~60 lines, 109 at `port-source`): the final diagram chase is extracted as
-- `injective_of_comm_of_exact`; what remains is the assembly — the compact cofiltered
-- exactness tool, the two limit identifications `iX`/`iZ` and the two alignment squares,
-- each a necessary input of that chase.  No construction to fix; not circular (the chase
-- lemma is generic and proved first).
theorem layerUniversalNormsToLimit_injective [TotallyDisconnectedSpace G]
    (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    Function.Injective (layerUniversalNormsToLimit (A := A) U n).hom := by
  classical
  have : Finite (G ⧸ U.toSubgroup) := inferInstance
  have : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  set α := normImageToCyclesTrans (A := A) U n with hαdef
  set β := normImageHomologyπTrans (A := A) U n with hβdef
  have hαβ : α ≫ β = 0 := normImageToCyclesTrans_comp_homologyπTrans (A := A) U n
  -- (1) middle exactness of the *limit* short complex from the compact cofiltered tool
  have hExact :=
    ContinuousCohomology.shortComplex_limit_exact_of_compact α β
      (fun V => normImageChainsTermTopology hlc U n V)
      (fun V => normImageCyclesCarrierTopology hlc U n V)
      (fun V => normImageChainsTermTopology_compactSpace hlc U n V)
      (fun V => normImageChainsTermTopology_t2Space hlc U n V)
      (fun V => normImageCyclesCarrierTopology_t2Space hlc U n V)
      (fun {V W} f => normImageChainsTerm_continuous_map hlc U n f)
      (fun V => normImageToCycles_continuous hlc U n V)
      hαβ
      (fun V => normImageLayerShortComplex_exact (A := A) U n V)
  rw [ShortComplex.moduleCat_exact_iff] at hExact
  -- (2) the two limit isos identifying the UN chain/cycle carriers with the diagram limits
  let iX : (chainsTermCone (A := A) U (n + 1)).pt ≅
      Limits.limit (chainsTermDiagram (A := A) U (n + 1)) :=
    (chainsTermConeIsLimit (A := A) U (n + 1)).conePointUniqueUpToIso (Limits.limit.isLimit _)
  let iZ : (cyclesCone (A := A) U n).pt ≅ Limits.limit (cyclesDiagram (A := A) U n) :=
    (cyclesConeIsLimit (A := A) U n).conePointUniqueUpToIso (Limits.limit.isLimit _)
  have hiXπ : ∀ V, iX.hom ≫ Limits.limit.π (chainsTermDiagram (A := A) U (n + 1)) V
      = (chainsTermCone (A := A) U (n + 1)).π.app V := fun V =>
    (chainsTermConeIsLimit (A := A) U (n + 1)).conePointUniqueUpToIso_hom_comp
      (Limits.limit.isLimit _) V
  have hiZπ : ∀ V, iZ.hom ≫ Limits.limit.π (cyclesDiagram (A := A) U n) V
      = (cyclesCone (A := A) U n).π.app V := fun V =>
    (cyclesConeIsLimit (A := A) U n).conePointUniqueUpToIso_hom_comp
      (Limits.limit.isLimit _) V
  -- (A) α-alignment: `toCycles(UN) ≫ iZ = iX ≫ limMap α`
  have hAlignα :
      (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).toCycles (n + 1) n ≫ iZ.hom
        = iX.hom ≫ Limits.limMap α := by
    refine Limits.limit.hom_ext (fun V => ?_)
    rw [Category.assoc, hiZπ V, Category.assoc, Limits.limMap_π, ← Category.assoc, hiXπ V]
    exact toCycles_cyclesCone_comm (A := A) U n V
  -- (B) β-alignment: `homologyπ(UN) ≫ layerUniversalNormsToLimit = iZ ≫ limMap β`
  have hAlignβ :
      groupHomology.π (layerUniversalNormsRep A U) n ≫ layerUniversalNormsToLimit (A := A) U n
        = iZ.hom ≫ Limits.limMap β := by
    refine Limits.limit.hom_ext (fun V => ?_)
    have hlhs : layerUniversalNormsToLimit (A := A) U n
          ≫ Limits.limit.π (normImageHomologyDiagram (A := A) U n) V
        = (layerUniversalNormsCone (A := A) U n).π.app V := by
      rw [layerUniversalNormsToLimit]; exact Limits.limit.lift_π _ V
    have hR : (iZ.hom ≫ Limits.limMap β)
          ≫ Limits.limit.π (normImageHomologyDiagram (A := A) U n) V
        = (cyclesCone (A := A) U n).π.app V ≫ β.app V := by
      rw [Category.assoc, Limits.limMap_π, ← Category.assoc]
      exact congrArg (fun m => m ≫ β.app V) (hiZπ V)
    rw [Category.assoc, hlhs]
    exact (homologyπ_layerUniversalNormsCone_comm (A := A) U n V).trans hR.symm
  -- (3) injectivity: the diagram chase `injective_of_comm_of_exact`.
  have hπ : Function.Surjective (groupHomology.π (layerUniversalNormsRep A U) n).hom := by
    have hs : Function.Surjective
        ((groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).homologyπ n).hom :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    exact hs
  exact injective_of_comm_of_exact (HomologicalComplex.toCycles_comp_homologyπ _ (n + 1) n) hπ
    ((ModuleCat.epi_iff_surjective iX.hom).1 inferInstance)
    ((ModuleCat.mono_iff_injective iZ.hom).1 inferInstance) hAlignα hAlignβ hExact

end ClassFieldTheory
