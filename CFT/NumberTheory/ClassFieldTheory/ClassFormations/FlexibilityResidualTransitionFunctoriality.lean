/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition


/-!
# Functoriality of the residual-rep homology transition `flexibilityResidualTransitionHomology`

The degree-`n` König fibre system of the general-degree flexibility bridge
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`) needs the
residual-rep analogues of `layerNormTransitionHomology_self` /
`layerNormTransitionHomology_comp` for the residual-rep homology-carrier
transition `flexibilityResidualTransitionHomology` defined in
`FlexibilityUNCarrierBridge.lean`:

* `flexibilityResidualTransitionHomology_self` — `N_{U/U}` is the identity on
  `Hₙ(G⧸U, A(U))`.
* `flexibilityResidualTransitionHomology_comp` — `N_{U/V} ∘ N_{V/W} = N_{U/W}` on
  the residual-rep homology carriers, for a nested chain `W ≤ V ≤ U` of open
  normal subgroups.
* `flexibilityResidualTransitionHomology_comp_apply` — the applied (elementwise)
  form of `_comp`.

Because `flexibilityResidualTransitionHomology F hWV n` is *definitionally* the
restricted whole-layer deflation `restrictedDeflationHomologyLE` (over the
residual submodules `F.sub ·`, via `F.transition_le`) followed by the restricted
third-isomorphism transport, these identities reduce directly to the restricted
homology-core laws proved in `RestrictedDeflationNeg.lean` /
`RestrictedDeflationTransition.lean`:

* `restrictedDeflationHomologyLE_self_transport` for `_self`;
* `restrictedDeflationHomologyLE_comp_layer` for `_comp`.

## Reuse

`flexibilityResidualTransitionHomology`, `restrictedDeflationHomologyLE_self_transport`,
`restrictedDeflationHomologyLE_comp_layer`, `FlexibleFamily.sub`,
`FlexibleFamily.sub_le_comap`, `FlexibleFamily.transition_le`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

omit [TotallyDisconnectedSpace G]

-- blueprint.tex cf:flexibility (residual-rep transition self/identity, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Identity (functoriality) of `flexibilityResidualTransitionHomology`**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For the
trivial layer `U = U` the residual-rep homology-carrier norm transition `N_{U/U}`
is the identity on `Hₙ(G⧸U, A(U))`.  This is the `A(·) = F.residualRep` analogue
of `layerNormTransitionHomology_self`; since
`flexibilityResidualTransitionHomology F (le_refl U) n` is definitionally the
restricted deflation followed by the trivial-layer transport, it reduces to the
restricted homology-core identity `restrictedDeflationHomologyLE_self_transport`
(corestricted to `F.sub U` via `F.transition_le`). -/
theorem flexibilityResidualTransitionHomology_self (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    flexibilityResidualTransitionHomology F (le_refl (U : Subgroup G)) n
      = 𝟙 (groupHomology (F.residualRep U) n) := by
  unfold flexibilityResidualTransitionHomology
  exact restrictedDeflationHomologyLE_self_transport (F.sub U) (F.sub_le_comap U)
    (F.transition_le (le_refl U)) n

-- blueprint.tex cf:flexibility (residual-rep transition composition, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Composition (functoriality) of `flexibilityResidualTransitionHomology`**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For a
nested chain `W ≤ V ≤ U` of open normal subgroups and `n ≥ 1`, the two-step
residual-rep homology-carrier norm transition equals the one-step transition:
`N_{U/V} ∘ N_{V/W} = N_{U/W}`.  The `A(·) = F.residualRep` analogue of
`layerNormTransitionHomology_comp`; since each transition is definitionally the
restricted deflation followed by the third-isomorphism transport, it reduces
(after associativity) to the restricted homology-core three-layer transitivity
`restrictedDeflationHomologyLE_comp_layer`, corestricted to `F.sub ·` via
`F.transition_le`. -/
theorem flexibilityResidualTransitionHomology_comp (F : FlexibleFamily A)
    {W V U : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    flexibilityResidualTransitionHomology F hWV n
        ≫ flexibilityResidualTransitionHomology F hVU n
      = flexibilityResidualTransitionHomology F (hWV.trans hVU) n := by
  unfold flexibilityResidualTransitionHomology
  simp only [Category.assoc]
  exact restrictedDeflationHomologyLE_comp_layer hWV hVU (F.sub W) (F.sub V) (F.sub U)
    (F.sub_le_comap W) (F.sub_le_comap V) (F.sub_le_comap U)
    (F.transition_le hWV) (F.transition_le hVU) (F.transition_le (hWV.trans hVU)) n

-- blueprint.tex cf:flexibility (residual-rep transition composition, applied form, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
/-- **Applied form of `flexibilityResidualTransitionHomology_comp`.**  For a
nested chain `W ≤ V ≤ U` of open normal subgroups, the two residual-rep
homology-carrier norm transitions compose on elements,
`N_{U/V}(N_{V/W}(w)) = N_{U/W}(w)`. -/
theorem flexibilityResidualTransitionHomology_comp_apply (F : FlexibleFamily A)
    {W V U : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n]
    (w : groupHomology (F.residualRep W) n) :
    (flexibilityResidualTransitionHomology F hVU n).hom
        ((flexibilityResidualTransitionHomology F hWV n).hom w)
      = (flexibilityResidualTransitionHomology F (hWV.trans hVU) n).hom w := by
  have h := flexibilityResidualTransitionHomology_comp F hWV hVU n
  have := congrArg (fun m => (ModuleCat.Hom.hom m) w) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

end ClassFieldTheory
