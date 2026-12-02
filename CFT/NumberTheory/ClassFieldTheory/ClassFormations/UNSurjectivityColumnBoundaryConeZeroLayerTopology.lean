/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnBoundaryConeZero

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFaithfulLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualInvariantsCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibilityResidualCompact

public import CFT.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Part 9: the degree-`0` flexibility-layer topology on `layerTateZeroSub`
and continuity of `unLayerTateZeroIso.hom`

Task `class-formations-6-5-5-5-3-4-3-1-3-3` (missing prerequisite of the
terminal-cone half of `class-formations-6-5-5-5-3-4-3-1-3`, blueprint
`\label{cf:tate-les-lc}`(i), terminal segment at `Θ⁰`).

The terminal degree-`0` cone `unSurjColumnδConeZero`
(`UNSurjectivityColumnBoundaryConeZero.lean`) has each leg carrying the additional
factor `unLayerTateZeroIso (unResidualFamily …) U`
(`= tateCohomologyZeroIso ((unResidualFamily …).residualRep U)`), landing in the
module-quotient degree-`0` flexibility layer
`ModuleCat.of k ((unResidualFamily …).layerTateZeroSub U)`.  This module supplies
the two missing ingredients:

1. a compact-Hausdorff topology `flexLayerTateZeroTopology` on
   `(F.residualRep U).ρ.invariants ⧸ normSubmodule (F.residualRep U)`
   (`= F.layerTateZeroSub U = flexibilityDiagramZero.obj U`), the quotient
   (`coinduced`-`mkQ`) topology from the residual invariants topology
   `flexResidualInvariantsTopology`, compatible with the degree-`0` fibre inverse
   system (`UNResidualFibreSystem.lean`) already built on that invariants
   topology; and
2. `continuous_tateCohomologyZeroIso_hom_flexLayer` / the `\UN` wrapper
   `unLayerTateZeroIso_continuous_hom`: continuity of
   `⇑(unLayerTateZeroIso (unResidualFamily …) U).hom.hom` from
   `unResidualFaithfulLayerTopology hA' hij U 0` to that topology.

## Route

Both are the flexibility-family analogue of the whole-group degree-`0`
presentation engine `continuous_tateCohomologyZeroIso_hom_wholeLayer`
(`DeflationTermCompact.lean`).  The degree-`0` short complex `flexLayerSc F U 0 =
(tateComplex (F.residualRep U)).sc 0` is *the same* short complex as its
whole-group counterpart (only the coefficient module — here the closed
subrepresentation `A(U) ⊆ A^U` — and its topology differ), so the algebraic
descent (`ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ`, the combined chain map `δ`,
and the cocycle-membership lemma) ports verbatim.  The one genuinely different
piece is continuity of the source-side cocycle lift `ψ : Z⁰ → (A(U))^{G/U}`,
`z ↦ z default`, which for the flexibility topologies is simply evaluation at
`default ∈ Fin 0 → G/U` (`continuous_apply`) landing in the *subspace* invariants
topology `flexResidualInvariantsTopology` — no auxiliary layer-inclusion embedding
is needed (unlike the whole-group construction, whose invariants topology lives at
a different level).

The `\UN` wrappers thread everything through
`(unResidualFamily A' A A'' i j hij).toFlexibleFamily`, whose `residualRep`,
term/layer objects and topologies are all definitionally the `FlexibleFamily`
ones (`UNResidualFaithfulLayerCompact.lean`, `UNResidualInvariantsCompact.lean`),
and `unLayerTateZeroIso F U = tateCohomologyZeroIso (F.residualRep U)`.

No new axioms; `lake build` must succeed.

## Reuse

`flexLayerTopology`, `flexLayerHomologyEquiv`, `flexLayerCycles`,
`flexCyclesTopology`, `flexLayerBoundaries`, `flexTermTopology`,
`flexCoeffTopology`, `flexResidualInvariantsTopology`,
`residualNormSubmodule_isClosed`, `flexResidualInvariants_compactSpace`/`_t2Space`/
`_isTopologicalAddGroup`, `tateCohomologyZeroIso`, `normSubmodule`,
`tateComplexScZeroIso`, `normShortComplexZero`, `invariants_eq_ker_d₀₁`,
`normSubmodule_map_ofEq`, `groupCohomology.cochainsIso₀`/`comp_d₀₁_eq`,
`Submodule.isQuotientMap_mkQ`, `Submodule.t3_quotient_of_isClosed`.
-/

@[expose] public section

open CategoryTheory ContinuousCohomology Representation

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

namespace FlexibleFamily

variable {A : Rep k G} (hlc : IsLevelCompact A) (F : FlexibleFamily A)
  (U : OpenNormalSubgroup G)

/-- Local name of the shared `ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ`
(`CFT/Algebra/Homology/ShortComplex/ModuleCat.lean`), which replaced this
module's own proof; kept so that the module's declarations are unchanged. -/
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ''
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) :=
  ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ γ z hz

/-- **Cocycle membership** for the degree-`0` flexibility-layer lift.  The image
under `cochainsIso₀` of a flexibility degree-`0` cocycle `z ∈ Z⁰ = ker (d 0 1)`
lands in `ker (d₀₁ (A(U))) = (A(U))^{G/U}`.  Flexibility-family analogue of
`wholeLayerZero_cochainsIso₀_mem`; the proof is generic in the coefficient. -/
-- blueprint.tex cf:universal-norms-lc; profinite-cohom:deflation (ii) deg 0
theorem flexLayerZero_cochainsIso₀_mem (z : ↥(flexLayerCycles F U 0)) :
    (groupCohomology.cochainsIso₀ (F.residualRep U)).hom.hom z.val
      ∈ LinearMap.ker (groupCohomology.d₀₁ (F.residualRep U)).hom := by
  -- Term-mode assembly (no transparency flag): the statement applies `cochainsIso₀`
  -- (domain `(inhomogeneousCochains _).X 0`) to `z.val : (flexLayerSc F U 0).X₂`, carriers
  -- that agree only through Mathlib's `CochainComplex.ConnectData.cochainComplex`, so `rw`
  -- cannot match here; `congrArg`/`Eq.trans` elaborate at default transparency.
  have hp : ((tateComplex (F.residualRep U)).d 0
      ((ComplexShape.up ℤ).next 0)).hom z.val = 0 := z.property
  have he : (1 : ℤ) = (ComplexShape.up ℤ).next 0 := by simp
  have hz : ((groupCohomology.inhomogeneousCochains (F.residualRep U)).d 0 1).hom z.val = 0 :=
    (congrArg (fun f => ModuleCat.Hom.hom f z.val)
      (HomologicalComplex.d_comp_XIsoOfEq_inv (tateComplex (F.residualRep U)) he 0)).symm.trans
      ((congrArg (HomologicalComplex.XIsoOfEq (tateComplex (F.residualRep U)) he).inv.hom hp).trans
        (map_zero _))
  exact (congrArg (fun f => ModuleCat.Hom.hom f z.val)
    (groupCohomology.comp_d₀₁_eq (F.residualRep U))).trans
    ((congrArg (groupCohomology.cochainsIso₁ (F.residualRep U)).hom.hom hz).trans (map_zero _))

/-- **The flexibility-layer cocycle lift `ψ`** of the degree-`0` presentation:
sends a degree-`0` cocycle `z ∈ Z⁰` to the invariant `(A(U))^{G/U}` obtained as the
`cochainsIso₀`-image of `z`, viewed inside the invariants via
`invariants_eq_ker_d₀₁`.  Flexibility-family analogue of `wholeLayerZeroLift`. -/
-- blueprint.tex cf:universal-norms-lc; profinite-cohom:deflation (ii) deg 0
noncomputable def flexLayerZeroLift (z : ↥(flexLayerCycles F U 0)) :
    (F.residualRep U).ρ.invariants :=
  (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ (F.residualRep U))).symm
    ⟨(groupCohomology.cochainsIso₀ (F.residualRep U)).hom.hom z.val,
      flexLayerZero_cochainsIso₀_mem F U z⟩

/-- The underlying `A(U)`-value of `flexLayerZeroLift`: the `cochainsIso₀`-image of the
cocycle (the unfolding point of `flexLayerZeroLift`). -/
theorem flexLayerZeroLift_coe (z : ↥(flexLayerCycles F U 0)) :
    ((flexLayerZeroLift F U z : (F.residualRep U).ρ.invariants) : ↥(F.residualRep U))
      = (groupCohomology.cochainsIso₀ (F.residualRep U)).hom.hom z.val :=
  rfl

/-- **Continuity of the flexibility-layer cocycle lift** `flexLayerZeroLift` for
`flexCyclesTopology` → `flexResidualInvariantsTopology`: on underlying `A(U)`-values it is
evaluation of the degree-`0` cochain at the unique point. -/
-- blueprint.tex cf:universal-norms-lc; profinite-cohom:deflation (ii) deg 0
theorem continuous_flexLayerZeroLift :
    @Continuous _ _ (flexCyclesTopology hlc F U 0) (flexResidualInvariantsTopology hlc F U)
      (flexLayerZeroLift F U) := by
  -- Continuity of ψ = flexLayerZeroLift : flexCyclesTopology → flexResidualInvariantsTopology.
  -- On underlying `A(U)` values ψ z = z default (evaluation at default).
  let tZ : TopologicalSpace ↥(flexLayerCycles F U 0) := flexCyclesTopology hlc F U 0
  let tCoeff : TopologicalSpace ↥(F.residualRep U) := flexCoeffTopology hlc F U
  let tTerm : TopologicalSpace ((tateComplex (F.residualRep U)).X 0) :=
    flexTermTopology hlc F U 0
  let tInv : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  have hfun : ∀ z : ↥(flexLayerCycles F U 0),
      (z.val default : ↥(F.residualRep U)) = Subtype.val (flexLayerZeroLift F U z) := by
    intro z
    rw [flexLayerZeroLift_coe]
    simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.funUnique_apply, Function.eval]
    exact congrArg (fun w => (z.val w : ↥(F.residualRep U)))
      (Subsingleton.elim (α := Fin 0 → G ⧸ U.toSubgroup) _ _)
  have heval : @Continuous _ _ (flexCyclesTopology hlc F U 0) (flexCoeffTopology hlc F U)
      (fun z : ↥(flexLayerCycles F U 0) => (z.val default : ↥(F.residualRep U))) := by
    have h1 : @Continuous _ _ (flexCyclesTopology hlc F U 0) (flexTermTopology hlc F U 0)
        (Subtype.val : ↥(flexLayerCycles F U 0) → (tateComplex (F.residualRep U)).X 0) :=
      continuous_induced_dom
    have h2 : @Continuous _ _ (flexTermTopology hlc F U 0) (flexCoeffTopology hlc F U)
        (fun f : (tateComplex (F.residualRep U)).X 0 =>
          (f default : ↥(F.residualRep U))) :=
      @continuous_apply (Fin 0 → (G ⧸ U.toSubgroup))
        (fun _ => ↥(F.residualRep U))
        (fun _ => flexCoeffTopology hlc F U) default
    exact h2.comp h1
  exact continuous_induced_rng.mpr (heval.congr hfun)

/-- **The flexibility-layer cocycle lift computes the presentation iso**: for a degree-`0`
cocycle `z`, `tateCohomologyZeroIso` sends the homology class of `z` to the
norm-quotient class of `flexLayerZeroLift F U z`. -/
-- blueprint.tex cf:universal-norms-lc; profinite-cohom:deflation (ii) deg 0
theorem tateCohomologyZeroIso_hom_flexLayerZeroLift (z : ↥(flexLayerCycles F U 0)) :
    ⇑(tateCohomologyZeroIso (F.residualRep U)).hom
        ((flexLayerHomologyEquiv F U 0).symm (Submodule.Quotient.mk z))
      = (normSubmodule (F.residualRep U)).mkQ (flexLayerZeroLift F U z) := by
  -- Length (~55 lines): extracted (with `continuous_flexLayerZeroLift`) from the 100-line
  -- proof of `exists_continuous_flexLayerZeroLift`, mirroring
  -- `tateCohomologyZeroIso_hom_wholeLayerHomologyEquiv_symm_mk` (DeflationTermCompact); the
  -- `Z/B` step is the shared upstream lemma
  -- `ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ` and the
  -- morphism-level unfolding of `tateCohomologyZeroIso` is the API lemma
  -- `tateCohomologyZeroIso_hom`. What remains is naming the chain map `δ`, its middle
  -- component, and the element-level assembly. No transparency flag: `hbig` closes by
  -- `exact congrArg _ key` after `rw [hmor]` (a `rw [ModuleCat.comp_apply]` would only match
  -- once Mathlib's `moduleCatLeftHomologyData` / `homologyFunctor` objects unfold).
  -- Strategy direct, not circular.
  -- Reduce the abstract homology equiv to the concrete `moduleCatHomologyIso.inv`.
  have hx : (flexLayerHomologyEquiv F U 0).symm (Submodule.Quotient.mk z)
      = (ShortComplex.moduleCatHomologyIso (flexLayerSc F U 0)).inv.hom
          (Submodule.Quotient.mk z) := rfl
  -- The combined chain map `δ = isoSc'.hom ≫ tateComplexScZeroIso.hom`.
  set δ : (tateComplex (F.residualRep U)).sc 0 ⟶
      normShortComplexZero (F.residualRep U) :=
    ((tateComplex (F.residualRep U)).isoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
      (tateComplexScZeroIso (F.residualRep U)).hom with hδ
  -- `δ.τ₂` is `cochainsIso₀` (the `isoSc'` middle component is the identity).
  have hδτ₂ : δ.τ₂.hom z.val
      = (groupCohomology.cochainsIso₀ (F.residualRep U)).hom.hom z.val := by
    rw [hδ]
    simp only [ShortComplex.comp_τ₂, tateComplexScZeroIso, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rfl
  -- Cocycle membership.
  have hz : δ.τ₂.hom z.val
      ∈ LinearMap.ker (normShortComplexZero (F.residualRep U)).g.hom := by
    rw [hδτ₂]
    exact flexLayerZero_cochainsIso₀_mem F U z
  -- Concrete `Z⁰/B⁰` homology-map identity for the combined chain map `δ`.
  have key := ShortComplex.moduleCatHomologyIso_hom_homologyMap_mkQ δ z hz
  -- Morphism-level unfolding of the presentation iso `tateCohomologyZeroIso`.
  have hmor : (tateCohomologyZeroIso (F.residualRep U)).hom
      = ShortComplex.homologyMap δ ≫
        ((normShortComplexZero (F.residualRep U)).moduleCatHomologyIso.hom ≫
          (Submodule.Quotient.equiv _ _
            (LinearEquiv.ofEq _ _
              (invariants_eq_ker_d₀₁ (F.residualRep U)))
            (normSubmodule_map_ofEq (F.residualRep U))).symm.toModuleIso.hom) := by
    rw [hδ, tateCohomologyZeroIso_hom]
  -- The invariants-level equality `e.symm ⟨δ.τ₂ z⟩ = ψ z`.
  have hlift : (LinearEquiv.ofEq _ _
        (invariants_eq_ker_d₀₁ (F.residualRep U))).symm
          ⟨δ.τ₂.hom z.val, hz⟩
      = flexLayerZeroLift F U z := by
    apply Subtype.ext
    rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, flexLayerZeroLift_coe]
    exact hδτ₂
  -- Assemble: unfold the presentation iso, apply `key`, then the quotient equiv.
  have hbig : ⇑(tateCohomologyZeroIso (F.residualRep U)).hom
        ((ShortComplex.moduleCatHomologyIso (flexLayerSc F U 0)).inv.hom
          (Submodule.Quotient.mk z))
      = ⇑(Submodule.Quotient.equiv _ _
            (LinearEquiv.ofEq _ _
              (invariants_eq_ker_d₀₁ (F.residualRep U)))
            (normSubmodule_map_ofEq (F.residualRep U))).symm.toModuleIso.hom
          (Submodule.Quotient.mk
            (⟨δ.τ₂.hom z.val, hz⟩ :
              LinearMap.ker (normShortComplexZero (F.residualRep U)).g.hom)) := by
    rw [hmor]
    exact congrArg _ key
  rw [hx, hbig]
  exact congrArg _ hlift

-- blueprint.tex cf:universal-norms-lc; profinite-cohom:deflation (ii) deg 0
/-- **Cocycle-level lift of the degree-`0` presentation iso** for the flexibility
family.  There is a map `ψ` from the flexibility cocycles `Z⁰ = flexLayerCycles F U
0` to the residual invariants `(A(U))^{G/U}`, continuous for `flexCyclesTopology`
→ `flexResidualInvariantsTopology`, whose induced map on the homology quotient
`Z⁰/B⁰ ≅ Ĥ⁰(G⧸U, A(U))` agrees, after the presentation iso `tateCohomologyZeroIso`,
with the norm-quotient projection `mkQ : (A(U))^{G/U} → (A(U))^{G/U} / N`.
Flexibility-family analogue of `exists_continuous_wholeLayerZeroLift`. -/
theorem exists_continuous_flexLayerZeroLift :
    ∃ ψ : ↥(flexLayerCycles F U 0) → (F.residualRep U).ρ.invariants,
      (@Continuous _ _ (flexCyclesTopology hlc F U 0)
        (flexResidualInvariantsTopology hlc F U) ψ) ∧
      (∀ z : ↥(flexLayerCycles F U 0),
        ⇑(tateCohomologyZeroIso (F.residualRep U)).hom
            ((flexLayerHomologyEquiv F U 0).symm (Submodule.Quotient.mk z))
          = (normSubmodule (F.residualRep U)).mkQ (ψ z)) :=
  ⟨flexLayerZeroLift F U, continuous_flexLayerZeroLift hlc F U,
    tateCohomologyZeroIso_hom_flexLayerZeroLift F U⟩

/-- **Degree-`0` flexibility-layer topology on the norm-quotient presentation**
`(A(U))^{G/U} / N_{G/U}(A(U))` (`= F.layerTateZeroSub U =
flexibilityDiagramZero.obj U`): the quotient (`coinduced`-`mkQ`) topology from the
residual invariants topology `flexResidualInvariantsTopology`.  Compatible with the
degree-`0` fibre inverse system of `UNResidualFibreSystem.lean`, which is built on
the same invariants topology and whose transition maps `tateZeroSubTransition` are
`Submodule.mapQ`s of the (continuous) `residualInvariantsTransition`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer topology at Θ⁰)
@[reducible] noncomputable def flexLayerTateZeroTopology :
    TopologicalSpace
      ((F.residualRep U).ρ.invariants ⧸ normSubmodule (F.residualRep U)) :=
  TopologicalSpace.coinduced ⇑(normSubmodule (F.residualRep U)).mkQ
    (flexResidualInvariantsTopology hlc F U)

/-- **The degree-`0` flexibility layer is compact** for `flexLayerTateZeroTopology`
(threading `hcl`): the continuous surjective quotient image of the compact residual
invariants (`flexResidualInvariants_compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer compact)
theorem flexLayerTateZeroTopology_compactSpace
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @CompactSpace _ (flexLayerTateZeroTopology hlc F U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  have : @CompactSpace _ tI := flexResidualInvariants_compactSpace hlc F U hcl
  let tT : TopologicalSpace _ := flexLayerTateZeroTopology hlc F U
  have hcont : @Continuous _ _ tI tT ⇑(normSubmodule (F.residualRep U)).mkQ :=
    continuous_coinduced_rng
  have hsurj : Function.Surjective ⇑(normSubmodule (F.residualRep U)).mkQ :=
    Submodule.mkQ_surjective _
  exact ⟨hsurj.range_eq ▸ isCompact_range hcont⟩

/-- **The degree-`0` flexibility layer is Hausdorff** for
`flexLayerTateZeroTopology` (threading `hcl`): the quotient of the compact-Hausdorff
topological additive group residual invariants by the **closed** submodule
`normSubmodule` (`residualNormSubmodule_isClosed`) is `T3`, hence `T2`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer Hausdorff)
theorem flexLayerTateZeroTopology_t2Space
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V))) :
    @T2Space _ (flexLayerTateZeroTopology hlc F U) := by
  let tI : TopologicalSpace ↥(F.residualRep U).ρ.invariants :=
    flexResidualInvariantsTopology hlc F U
  have : @IsTopologicalAddGroup _ tI _ :=
    flexResidualInvariants_isTopologicalAddGroup hlc F U
  have hclosed : @IsClosed _ tI (SetLike.coe (normSubmodule (F.residualRep U))) :=
    residualNormSubmodule_isClosed hlc F U hcl
  have h3 := @Submodule.t3_quotient_of_isClosed k
      ↥(F.residualRep U).ρ.invariants _ _ _ tI
      (normSubmodule (F.residualRep U)) _ hclosed
  exact @T25Space.t2Space _ _ (@T3Space.t25Space _ _ h3)

/-- **Degree-`0` flexibility presentation continuity** (`cf:tate-les-lc`(i)).  The
`tateCohomologyZeroIso (F.residualRep U)` presentation iso
`Ĥ⁰(G⧸U, A(U)) ≅ (A(U))^{G/U} / N` is continuous from the flexibility layer
topology `flexLayerTopology hlc F U 0` to the degree-`0` flexibility-layer topology
`flexLayerTateZeroTopology`.  Flexibility-family analogue of
`continuous_tateCohomologyZeroIso_hom_wholeLayer`. -/
-- blueprint.tex cf:tate-les-lc(i); profinite-cohom:deflation (ii) deg 0
theorem continuous_tateCohomologyZeroIso_hom_flexLayer :
    @Continuous _ _ (flexLayerTopology hlc F U 0) (flexLayerTateZeroTopology hlc F U)
      ⇑(tateCohomologyZeroIso (F.residualRep U)).hom := by
  obtain ⟨ψ, hψc, hdesc⟩ := exists_continuous_flexLayerZeroLift hlc F U
  let tL : TopologicalSpace ((tateCohomologyFunctor 0).obj (F.residualRep U)) :=
    flexLayerTopology hlc F U 0
  let tQ : TopologicalSpace (flexLayerQuot F U 0) := flexQuotTopology hlc F U 0
  let tC : TopologicalSpace ↥(flexLayerCycles F U 0) := flexCyclesTopology hlc F U 0
  let tI : TopologicalSpace ((F.residualRep U).ρ.invariants) :=
    flexResidualInvariantsTopology hlc F U
  let tT : TopologicalSpace
      ((F.residualRep U).ρ.invariants ⧸ normSubmodule (F.residualRep U)) :=
    flexLayerTateZeroTopology hlc F U
  -- `mkQ` into the coinduced presentation quotient is continuous.
  have hmkI : @Continuous _ _ tI tT ⇑(normSubmodule (F.residualRep U)).mkQ :=
    continuous_coinduced_rng
  have key : @Continuous _ _ tC tT
      (fun z => (normSubmodule (F.residualRep U)).mkQ (ψ z)) :=
    hmkI.comp hψc
  -- Descend across the homology quotient `Z⁰/B⁰` via the quotient universal property.
  have hφq : @Continuous _ _ tQ tT
      (fun q => ⇑(tateCohomologyZeroIso (F.residualRep U)).hom
        ((flexLayerHomologyEquiv F U 0).symm q)) := by
    refine ((flexLayerBoundaries F U 0).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Submodule.mkQ_apply]
    exact (hdesc z).symm
  -- Transport across the homology-model add-equivalence (inducing by `rfl`).
  have heV : @Continuous _ _ tL tQ ⇑(flexLayerHomologyEquiv F U 0) :=
    (Equiv.toHomeomorphOfIsInducing (flexLayerHomologyEquiv F U 0).toEquiv ⟨rfl⟩).continuous
  have hcomp : @Continuous _ _ tL tT
      (fun x => (fun q => ⇑(tateCohomologyZeroIso (F.residualRep U)).hom
        ((flexLayerHomologyEquiv F U 0).symm q)) (flexLayerHomologyEquiv F U 0 x)) :=
    hφq.comp heV
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

end FlexibleFamily

/-! ## The `\UN` wrappers -/

variable {A' A A'' : Rep k G}

/-- **Degree-`0` flexibility-layer topology on `layerTateZeroSub`** for the faithful
residual family (`cf:tate-les-lc`(i), terminal segment at `Θ⁰`).  The quotient
(`coinduced`-`mkQ`) topology on
`ModuleCat.of k ((unResidualFamily A' A A'' i j hij).layerTateZeroSub U) =
flexibilityDiagramZero.obj U` from the `\UN` residual invariants topology
`unFlexResidualInvariantsTopology`.  `\UN` instantiation of
`FlexibleFamily.flexLayerTateZeroTopology` through `toFlexibleFamily`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer topology, UN column)
@[reducible] noncomputable def unLayerTateZeroLayerTopology (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    TopologicalSpace
      ((unResidualFamily A' A A'' i j hij).layerTateZeroSub U) :=
  FlexibleFamily.flexLayerTateZeroTopology hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U

/-- **The degree-`0` `\UN` flexibility layer is compact** (threading `hi`, `hj`). -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer compact, UN column)
theorem unLayerTateZeroLayerTopology_compactSpace (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (unLayerTateZeroLayerTopology hA' hij U) :=
  FlexibleFamily.flexLayerTateZeroTopology_compactSpace hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj)

/-- **The degree-`0` `\UN` flexibility layer is Hausdorff** (threading `hi`, `hj`).
-/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 flexibility layer Hausdorff, UN column)
theorem unLayerTateZeroLayerTopology_t2Space (hA' : IsLevelCompact A')
    (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0)
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) :
    @T2Space _ (unLayerTateZeroLayerTopology hA' hij U) :=
  FlexibleFamily.flexLayerTateZeroTopology_t2Space hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U
    (unResidualFaithful_isClosed_sub hA' hA hA'' hij hi hj)

/-- **Continuity of `unLayerTateZeroIso.hom`** (`cf:tate-les-lc`(i), terminal
segment at `Θ⁰`).  The degree-`0` identification
`unLayerTateZeroIso (unResidualFamily A' A A'' i j hij) U
(= tateCohomologyZeroIso ((unResidualFamily …).residualRep U))` has continuous
`.hom.hom` from the faithful residual-flexibility layer topology
`unResidualFaithfulLayerTopology hA' hij U 0` (`UNResidualFaithfulLayerCompact.lean`)
to the degree-`0` flexibility-layer topology `unLayerTateZeroLayerTopology`.

`\UN` instantiation of `FlexibleFamily.continuous_tateCohomologyZeroIso_hom_flexLayer`
through `toFlexibleFamily`: `unResidualFaithfulLayerTopology hA' hij U 0 =
flexLayerTopology hA' (…).toFlexibleFamily U 0`, `unLayerTateZeroLayerTopology =
flexLayerTateZeroTopology …`, and `unLayerTateZeroIso F U =
tateCohomologyZeroIso (F.residualRep U)` (all definitionally). -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 target identification continuity, UN column)
theorem unLayerTateZeroIso_continuous_hom (hA' : IsLevelCompact A')
    {i : A' ⟶ A} {j : A ⟶ A''} (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    @Continuous _ _
      (unResidualFaithfulLayerTopology hA' hij U 0)
      (unLayerTateZeroLayerTopology hA' hij U)
      ⇑(unLayerTateZeroIso (unResidualFamily A' A A'' i j hij) U).hom.hom :=
  FlexibleFamily.continuous_tateCohomologyZeroIso_hom_flexLayer hA'
    (unResidualFamily A' A A'' i j hij).toFlexibleFamily U

end ClassFieldTheory
