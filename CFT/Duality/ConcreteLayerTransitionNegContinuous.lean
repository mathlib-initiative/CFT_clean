/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.ConcreteLayerTransition
import CFT.Duality.DeflationChainMapNegContinuous

/-!
# Duality — continuity of `concreteLayerTransition` in negative degrees (`i ≤ -1`)

This module discharges task `dual-3-2-2-2-2-2`: the concrete deflation transition
`concreteLayerTransition A C hVU (Int.negSucc n) hi` on the finite-layer
subquotient model `finiteLayerQuot = Zⁱ/Bⁱ` is continuous for the
`quotTopology` structures of `CFT/Duality/FiniteLayerCompact.lean`.

At the negative index `i = -(n+1)` the transition is the `Submodule.mapQ`
induced by the corestricted cocycle map `deflNegCyclesMap A C hVU n`.  The proof
mirrors the descent pattern of `termTopology_continuous_moduleCatToCycles`
(FiniteLayerCompact.lean):

* `quotTopology` is `QuotientModule.Quotient.topologicalSpace` on
  `cyclesTopology`; a map *out* of the quotient is continuous iff its composite
  with the quotient projection `mkQ` is continuous (`IsQuotientMap.continuous_iff`,
  `Submodule.isQuotientMap_mkQ`).  Since
  `mapQ ∘ mkQ_V = mkQ_U ∘ deflNegCyclesMap` (`Submodule.mapQ_apply`) and `mkQ_U`
  is continuous, this reduces to continuity of `deflNegCyclesMap` on the cocycles.
* `cyclesTopology` is the induced subtype topology on `Zⁱ`; continuity into it is
  continuity of `Subtype.val ∘ deflNegCyclesMap` (`continuous_induced_rng`), which
  is (defeq, `deflNegCyclesMap = LinearMap.restrict (deflNegTermMap).hom …`)
  `(deflNegTermMap A C hVU n).hom ∘ Subtype.val`, continuous by
  `termTopology_continuous_deflNegTermMap` (`dual-3-2-2-2-2-1`) precomposed with
  the continuous inclusion `Subtype.val` (`continuous_induced_dom`).

No topology is redefined.  Faithful to blueprint `profinite-cohom:deflation`.
-/

open CategoryTheory Rep CFT.ProfiniteCohomology CFT.ClassFormations CFT.Foundations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of `deflNegCyclesMap`** for the subspace `cyclesTopology`
structures (`dual-3-2-2-2-2-2`, cocycle step).  The corestricted cocycle map
`deflNegCyclesMap A C hVU n : Zⁱ_V → Zⁱ_U` (`i = -(n+1)`) is continuous for the
induced subtype topologies on the cocycles. -/
-- blueprint.tex profinite-cohom:deflation (continuity of the corestricted cocycle map)
theorem cyclesTopology_continuous_deflNegCyclesMap (n : ℕ) :
    @Continuous _ _ (cyclesTopology A C hlc V (-(n + 1 : ℤ)))
      (cyclesTopology A C hlc U (-(n + 1 : ℤ)))
      ⇑(deflNegCyclesMap A C hVU n) := by
  let tX₂V : TopologicalSpace
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X (-(n + 1 : ℤ))) :=
    termTopology A C hlc V (-(n + 1 : ℤ))
  let tX₂U : TopologicalSpace
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X (-(n + 1 : ℤ))) :=
    termTopology A C hlc U (-(n + 1 : ℤ))
  let tCycV : TopologicalSpace ↥(finiteLayerCycles A C V (-(n + 1 : ℤ))) :=
    cyclesTopology A C hlc V (-(n + 1 : ℤ))
  -- Continuity into the induced subtype topology on `Zⁱ_U`; the composite
  -- `Subtype.val ∘ deflNegCyclesMap` is `(deflNegTermMap).hom ∘ Subtype.val`
  -- (`deflNegCyclesMap_apply_coe`).
  refine continuous_induced_rng.mpr ?_
  exact ((termTopology_continuous_deflNegTermMap A C hlc hVU n).comp
    continuous_induced_dom).congr fun y => (deflNegCyclesMap_apply_coe A C hVU n y).symm

-- blueprint.tex profinite-cohom:deflation (concreteLayerTransition continuous, i ≤ -1)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of `concreteLayerTransition` in negative degrees** (`dual-3-2-2-2-2-2`,
blueprint.tex `profinite-cohom:deflation`).  For `i = Int.negSucc n = -(n+1)`, the
concrete deflation transition `concreteLayerTransition A C hVU (Int.negSucc n) hi`
is continuous for the `quotTopology` structures on `Zⁱ/Bⁱ`.

Since `concreteLayerTransition ... (Int.negSucc n) hi` reduces to the
`Submodule.mapQ` induced by `deflNegCyclesMap` (`i = -(n+1)`), we prove
continuity of that `mapQ` and transport it back to the `Int.negSucc n` index.
The quotient step is the standard descent: a map *out* of the quotient is
continuous iff its composite with `mkQ` is (`IsQuotientMap.continuous_iff`), and
`mapQ ∘ mkQ_V = mkQ_U ∘ deflNegCyclesMap` (`Submodule.mapQ_apply`), reducing to
`cyclesTopology_continuous_deflNegCyclesMap`. -/
theorem concreteLayerTransition_continuous_neg (n : ℕ)
    (hi : (Int.negSucc n : ℤ) ≤ 0) :
    @Continuous _ _ (quotTopology A C hlc V (Int.negSucc n))
      (quotTopology A C hlc U (Int.negSucc n))
      (concreteLayerTransition A C hVU (Int.negSucc n) hi) := by
  -- Fix the cocycle subspace topologies / module structures used by `quotTopology`.
  let tCycV : TopologicalSpace ↥(finiteLayerCycles A C V (-(n + 1 : ℤ))) :=
    cyclesTopology A C hlc V (-(n + 1 : ℤ))
  let tCycU : TopologicalSpace ↥(finiteLayerCycles A C U (-(n + 1 : ℤ))) :=
    cyclesTopology A C hlc U (-(n + 1 : ℤ))
  let := (finiteLayerCycles A C V (-(n + 1 : ℤ))).module
  let := (finiteLayerCycles A C U (-(n + 1 : ℤ))).module
  -- Continuity of the `-(n+1)` `Submodule.mapQ` for the quotient topologies, proved
  -- here so that the module instances above are in scope while it is elaborated.
  have Hmap : @Continuous _ _ (quotTopology A C hlc V (-(n + 1 : ℤ)))
      (quotTopology A C hlc U (-(n + 1 : ℤ)))
      ⇑(Submodule.mapQ (finiteLayerBoundaries A C V (-(n + 1 : ℤ)))
          (finiteLayerBoundaries A C U (-(n + 1 : ℤ))) (deflNegCyclesMap A C hVU n)
          (fun y hy => deflNegTermMap_mapsTo_boundaries A C hVU n y hy)) := by
    let tQV : TopologicalSpace (finiteLayerQuot A C V (-(n + 1 : ℤ))) :=
      quotTopology A C hlc V (-(n + 1 : ℤ))
    let tQU : TopologicalSpace (finiteLayerQuot A C U (-(n + 1 : ℤ))) :=
      quotTopology A C hlc U (-(n + 1 : ℤ))
    have hqm := Submodule.isQuotientMap_mkQ (finiteLayerBoundaries A C V (-(n + 1 : ℤ)))
    refine hqm.continuous_iff.mpr ?_
    -- The composite `mapQ ∘ mkQ_V = mkQ_U ∘ deflNegCyclesMap`.
    have hcomp : ∀ x, (finiteLayerBoundaries A C U (-(n + 1 : ℤ))).mkQ
          (deflNegCyclesMap A C hVU n x)
        = Submodule.mapQ (finiteLayerBoundaries A C V (-(n + 1 : ℤ)))
          (finiteLayerBoundaries A C U (-(n + 1 : ℤ))) (deflNegCyclesMap A C hVU n)
          (fun y hy => deflNegTermMap_mapsTo_boundaries A C hVU n y hy)
          ((finiteLayerBoundaries A C V (-(n + 1 : ℤ))).mkQ x) := by
      intro x
      simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
    exact ((finiteLayerBoundaries A C U (-(n + 1 : ℤ))).continuous_mkQ.comp
      (cyclesTopology_continuous_deflNegCyclesMap A C hlc hVU n)).congr hcomp
  -- Move `Hmap` from the `-(n+1)` index to `Int.negSucc n` (`Int.negSucc_eq`), where
  -- `concreteLayerTransition` is the `mapQ` above (`concreteLayerTransition_neg_succ`).
  have key : ∀ (j : ℤ) (e : j = -(n + 1 : ℤ)) (hj : j ≤ 0),
      @Continuous _ _ (quotTopology A C hlc V j) (quotTopology A C hlc U j)
        (concreteLayerTransition A C hVU j hj) := by
    intro j e hj
    subst e
    rw [concreteLayerTransition_neg_succ]
    exact Hmap
  exact key _ (Int.negSucc_eq n) hi

end CFT.Duality
