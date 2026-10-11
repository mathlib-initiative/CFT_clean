/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ConcreteLayerTransition

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationZeroCyclesMap


/-!
# Duality — continuity of `concreteLayerTransition` at degree `0`

This module discharges task `dual-3-2-2-2-2-3`: the concrete deflation transition
`concreteLayerTransition A C hVU 0 hi` on the finite-layer subquotient model
`finiteLayerQuot = Z⁰/B⁰` is continuous for the `quotTopology` structures of
`CFT/Duality/FiniteLayerCompact.lean`.

At degree `0`, `concreteLayerTransition A C hVU 0 hi = deflationTateZeroConcrete
A C hVU` (the `Int.ofNat 0` match arm).  The abstract iso-conjugated definition of
`deflationTateZeroConcrete` (through `ShortComplex.moduleCatHomologyIso` and
`tateCohomologyZeroIso`) is not manifestly continuous for the concrete
`quotTopology`/`cyclesTopology`; the bridge
`deflationTateZeroConcrete_eq_mapQ` (`dual-3-2-2-2-2-3-1`) rewrites it as the
`Submodule.mapQ` induced by the direct degree-0 cocycle map
`deflZeroCyclesMap A C hVU` (`dual-3-2-2-2-2-3-1-1`).  The proof then mirrors the
negative-degree descent of `concreteLayerTransition_continuous_neg`
(`dual-3-2-2-2-2-2`):

* `quotTopology` is `QuotientModule.Quotient.topologicalSpace` on
  `cyclesTopology`; a map *out* of the quotient is continuous iff its composite
  with the quotient projection `mkQ` is (`IsQuotientMap.continuous_iff`,
  `Submodule.isQuotientMap_mkQ`).  Since
  `mapQ ∘ mkQ_V = mkQ_U ∘ deflZeroCyclesMap` (`Submodule.mapQ_apply`) and `mkQ_U`
  is continuous, this reduces to continuity of `deflZeroCyclesMap` on the
  cocycles (`cyclesTopology_continuous_deflZeroCyclesMap`, `dual-3-2-2-2-2-3-2`).

No topology is redefined.  Faithful to blueprint `profinite-cohom:deflation` (ii).
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology ClassFieldTheory TateCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of `deflZeroCyclesMap`** for the subspace `cyclesTopology`
structures (`dual-3-2-2-2-2-3-2`, cocycle step).  The direct degree-0 cocycle
deflation `deflZeroCyclesMap A C hVU : Z⁰_V → Z⁰_U` is continuous for the induced
subtype topologies on the cocycles.

On underlying `Hom(A,C)` vectors this map is the identity on `Hom^G`
(`deflZeroCyclesEquivIso_deflZeroCyclesMap` + `deflZeroInvMap_coe`); continuity
for `cyclesTopology` (induced from `termTopology`/`coeffTopology`) is the
identity-on-`Hom^G` coefficient-map continuity, of the same
`hlc.continuous_sigmaMap`/`continuous_invariantsInclToFixed` flavour used in the
negative branch. -/
-- blueprint.tex profinite-cohom:deflation (ii) (continuity of the degree-0 cocycle map)
theorem cyclesTopology_continuous_deflZeroCyclesMap :
    @Continuous _ _ (cyclesTopology A C hlc V 0) (cyclesTopology A C hlc U 0)
      ⇑(deflZeroCyclesMap A C hVU) := by
  -- Length (~60 lines): necessary as written. A third of it pins the carriers and topologies
  -- (`quotientToInvariants` vs `(tateComplex _).X 0`, the `toIntModule` diamond on invariants);
  -- the rest is the four continuous factors (a)–(d) of the composite defining
  -- `deflZeroCyclesMap`, each a one-step Mathlib fact. No general lemma to extract: the factors
  -- are specific to the degree-0 identification `Z⁰ ≅ Hom^G`, used only here; the strategy is
  -- direct (compose, then `Continuous.congr` with the value identity), not circular.
  -- Local coefficient representations `Hom(A,C)^M` (matches the private `coeffM`
  -- abbrev used in `DeflationZeroCyclesMap`/`FiniteLayerCompact`, defeq).
  let cV : Rep ℤ (G ⧸ (V : Subgroup G)) := Rep.quotientToInvariants (homRep A C) (V : Subgroup G)
  let cU : Rep ℤ (G ⧸ (U : Subgroup G)) := Rep.quotientToInvariants (homRep A C) (U : Subgroup G)
  let := cV.hV2
  let := cU.hV2
  let : Module ℤ (Representation.invariants cV.ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants cU.ρ) := Submodule.module _
  -- Ambient topologies used throughout (as instances, so the induced-topology
  -- API applies without `@`).
  let τVc : TopologicalSpace ↥cV := coeffTopology A C hlc V
  let τUc : TopologicalSpace ↥cU := coeffTopology A C hlc U
  let τVi : TopologicalSpace ↥(Representation.invariants cV.ρ) :=
    TopologicalSpace.induced Subtype.val τVc
  let τUi : TopologicalSpace ↥(Representation.invariants cU.ρ) :=
    TopologicalSpace.induced Subtype.val τUc
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V 0) := cyclesTopology A C hlc V 0
  let tZU : TopologicalSpace ↥(finiteLayerCycles A C U 0) := cyclesTopology A C hlc U 0
  let tXV : TopologicalSpace ((tateComplex cV).X 0) := termTopology A C hlc V 0
  let tXU : TopologicalSpace ((tateComplex cU).X 0) := termTopology A C hlc U 0
  -- (a) Continuity of `φ_V := (deflZeroCyclesEquivIso V).hom.hom : Z⁰_V → Hom^G_V`.
  --     Its underlying `cV` value is `cochainsIso₀_V.hom ∘ (·).val`
  --     (`deflZeroCyclesEquivIso_hom_val`), which is `eval default ∘ Subtype.val`.
  have hφV : @Continuous _ _ tZV τVi
      (fun x : ↥(finiteLayerCycles A C V 0) => (deflZeroCyclesEquivIso A C V).hom.hom x) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘
          (fun x : ↥(finiteLayerCycles A C V 0) => (deflZeroCyclesEquivIso A C V).hom.hom x))
        = (fun x : ↥(finiteLayerCycles A C V 0) =>
            (groupCohomology.cochainsIso₀ cV).hom.hom (x : (finiteLayerSc A C V 0).X₂)) := by
      funext x; exact deflZeroCyclesEquivIso_hom_val A C V x
    rw [hval]
    have hev : @Continuous _ _ tXV τVc
        (fun f : ((tateComplex cV).X 0) => (groupCohomology.cochainsIso₀ cV).hom.hom f) :=
      (continuous_apply (default : Fin 0 → (G ⧸ (V : Subgroup G)))).congr (fun f => by
        simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom,
          ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funUnique_apply,
          Function.eval]
        exact congrArg f (Subsingleton.elim _ _))
    exact hev.comp continuous_induced_dom
  -- (b) Continuity of `deflZeroInvMap : Hom^G_V → Hom^G_U`.
  have hdefl : @Continuous _ _ τVi τUi ⇑(deflZeroInvMap A C hVU) :=
    coeffTopology_continuous_deflZeroInvMap A C hlc hVU
  -- (c) Continuity of `Subtype.val : Hom^G_U → cU`.
  have hvalU : @Continuous _ _ τUi τUc
      (Subtype.val : ↥(Representation.invariants cU.ρ) → ↥cU) :=
    continuous_induced_dom
  -- (d) Continuity of `cochainsIso₀_U.inv : cU → X⁰_U` (constant insertion into a Pi).
  have hinv : @Continuous _ _ τUc tXU
      (fun v : ↥cU => (groupCohomology.cochainsIso₀ cU).inv.hom v) := by
    refine continuous_pi (fun _ => ?_)
    exact continuous_id
  -- Reduce to continuity of `Subtype.val ∘ deflZeroCyclesMap`, then compose (a)–(d).
  refine continuous_induced_rng.mpr ?_
  have hcomp := hinv.comp (hvalU.comp (hdefl.comp hφV))
  refine hcomp.congr (fun x => ?_)
  -- Value identity: `cochainsIso₀_U.inv (deflZeroInvMap (φ_V x)).val = (deflZeroCyclesMap x).val`.
  -- [BUMP A.1] `rw [Function.comp_apply]` no longer matches the `∘`-chain whose factors live at
  -- different carrier presentations; `comp_apply` is `rfl`, so compose as a term.
  exact (congrArg (groupCohomology.cochainsIso₀ cU).inv.hom
      (deflZeroCyclesMap_val_cochainsIso A C hVU x).symm).trans
    (ModuleCat.inv_hom_apply (groupCohomology.cochainsIso₀ cU)
      ((deflZeroCyclesMap A C hVU x).val))

-- blueprint.tex profinite-cohom:deflation (ii) (concreteLayerTransition continuous, i = 0)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of `concreteLayerTransition` at degree `0`** (`dual-3-2-2-2-2-3`,
blueprint.tex `profinite-cohom:deflation` (ii)).  For `i = 0`, the concrete
deflation transition `concreteLayerTransition A C hVU 0 hi` is continuous for the
`quotTopology` structures on `Z⁰/B⁰`.

Since `concreteLayerTransition ... 0 hi = deflationTateZeroConcrete A C hVU` (the
`Int.ofNat 0` arm), and `deflationTateZeroConcrete_eq_mapQ` rewrites the latter as
the `Submodule.mapQ` induced by `deflZeroCyclesMap`, we prove continuity of that
`mapQ`.  The quotient step is the standard descent: a map *out* of the quotient is
continuous iff its composite with `mkQ` is (`IsQuotientMap.continuous_iff`), and
`mapQ ∘ mkQ_V = mkQ_U ∘ deflZeroCyclesMap` (`Submodule.mapQ_apply`), reducing to
`cyclesTopology_continuous_deflZeroCyclesMap`. -/
theorem concreteLayerTransition_continuous_zero (hi : (0 : ℤ) ≤ 0) :
    @Continuous _ _ (quotTopology A C hlc V 0) (quotTopology A C hlc U 0)
      (concreteLayerTransition A C hVU 0 hi) := by
  -- At `i = 0`, `concreteLayerTransition ... 0 hi = deflationTateZeroConcrete`, which is the
  -- `Z⁰/B⁰`-level `Submodule.mapQ` of `deflZeroCyclesMap`; conclude by quotient descent.
  rw [concreteLayerTransition_zero, deflationTateZeroConcrete_eq_mapQ A C hVU]
  exact quotTopology_continuous_mapQ A C hlc 0 (deflZeroCyclesMap A C hVU)
    (fun y hy => deflZeroCyclesMap_mapsTo_boundaries A C hVU y hy)
    (cyclesTopology_continuous_deflZeroCyclesMap A C hlc hVU)

end TateCohomology
