/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreePresentation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationNormBridge


/-!
# Functoriality of the homology-carrier norm transition `layerNormTransitionHomology`

The degree-`n` König fibre system of the general-degree flexibility bridge
(`\label{cf:flexibility}`, `i ≤ -2`) needs the whole-layer analogues of the
module-level `layerNormTransition_self` / `layerNormTransition_comp`
(`UniversalNormLimits.lean`) for the homology-carrier norm transition
`layerNormTransitionHomology` defined in `GeneralDegreePresentation.lean`:

* `layerNormTransitionHomology_self` — `N_{V/V}` is the identity on
  `Hₙ(G/V, A^V)`.
* `layerNormTransitionHomology_comp` — `N_{U/V} ∘ N_{V/W} = N_{U/W}` on the
  homology carriers, for a nested chain `W ≤ V ≤ U` of open normal subgroups.

These are the profinite (`OpenNormalSubgroup`) analogues of
`ContinuousCohomology.deflationHomology_comp_layer`, proved directly here
because the underlying `deflationHomology`/`groupHomology.map` factors of
`layerNormTransitionHomology` live over the finite quotient groups `G ⧸ V`, while
the ambient `G` is profinite (no `Fintype G`).  We mirror the descent style of
`restrictedDeflationHomologyLE_comp_layer` (`RestrictedDeflationNeg.lean`): fold
each factor to a single `groupHomology.map` (`deflationHomology_as_map`), fuse
with `groupHomology.map_comp`, and close with `groupHomology_map_hom_congr`,
whose group-hom compatibility is `infTransEquiv_comp_mk'_mk'` and whose
coefficient compatibility is the layer norm multiplicativity below, which reduces
to `layerNormTransition_comp`.

## Reuse

`layerNormTransitionHomology`, `deflationHomology`, `deflationHomology_as_map`,
`quotOfQuot`, `groupHomology.map`, `groupHomology_map_hom_congr`,
`infTransEquiv`, `infTransEquiv_comp_mk'_mk'`, `infTransCoeffIso`,
`infTransCoeffLinearEquiv`, `resSymmResHom`, `normToInvariants`,
`normEndo_quotOfQuot_coe`, `layerNormTransition_comp`, `layerNormTransition_self`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Layer multiplicativity of the coefficient norm, profinite/open-normal
version** (`\label{profinite-cohom:def-comp-def}`).  This is the
`OpenNormalSubgroup` analogue of
`ContinuousCohomology.normToInvariants_layer_mul` (which is stated over a
`Fintype` group): for a nested normal chain `W ≤ V ≤ U` of open normal
subgroups, the composite of the layer norms `N_{V/W}` and `N_{U/V}` equals the
one-step layer norm `N_{U/W}`, once all three targets are matched to the honest
fixed modules through the third-isomorphism coefficient identification
`infTransCoeffLinearEquiv`.  Underlying-vector content: both routes are the layer
norm transition `layerNormTransition`, whose transitivity is
`layerNormTransition_comp`. -/
-- blueprint.tex profinite-cohom:def-comp-def / cf:universal-norms (layer norm mul, profinite)
theorem normToInvariants_layer_mul_open {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : (Rep.quotientToInvariants A W.toSubgroup).V) :
    infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup hVU
        (normToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          (infTransCoeffLinearEquiv A W.toSubgroup V.toSubgroup hWV
            (normToInvariants (Rep.quotientToInvariants A W.toSubgroup)
              (quotOfQuot W.toSubgroup V.toSubgroup) x)))
      = infTransCoeffLinearEquiv A W.toSubgroup U.toSubgroup (hWV.trans hVU)
          (normToInvariants (Rep.quotientToInvariants A W.toSubgroup)
            (quotOfQuot W.toSubgroup U.toSubgroup) x) := by
  classical
  -- `infTransCoeffLinearEquiv` is the identity on underlying `A`-vectors, and
  -- `normToInvariants … = normEndo …` on underlying vectors, which is
  -- `layerNormTransition` (`normEndo_quotOfQuot_coe`).  So both routes reduce to
  -- `layerNormTransition`, whose transitivity is `layerNormTransition_comp`.
  -- A generic underlying-vector reduction: for any nested `X ≤ Y` and any
  -- `v : A^X`, the `infTransCoeff`-transported layer norm is `layerNormTransition`.
  have step : ∀ {X Y : OpenNormalSubgroup G} (hXY : (X : Subgroup G) ≤ (Y : Subgroup G))
      (v : (Rep.quotientToInvariants A X.toSubgroup).V),
      ((infTransCoeffLinearEquiv A X.toSubgroup Y.toSubgroup hXY
          (normToInvariants (Rep.quotientToInvariants A X.toSubgroup)
            (quotOfQuot X.toSubgroup Y.toSubgroup) v) :
              (Rep.quotientToInvariants A Y.toSubgroup).V) : A)
        = ((layerNormTransition (A := A) hXY v : Rep.quotientToInvariants A Y.toSubgroup) : A) := by
    intro X Y hXY v
    have e1 : ((infTransCoeffLinearEquiv A X.toSubgroup Y.toSubgroup hXY
            (normToInvariants (Rep.quotientToInvariants A X.toSubgroup)
              (quotOfQuot X.toSubgroup Y.toSubgroup) v) :
                (Rep.quotientToInvariants A Y.toSubgroup).V) : A)
          = ((normEndo (Rep.quotientToInvariants A X.toSubgroup)
              (quotOfQuot X.toSubgroup Y.toSubgroup) v :
                (Rep.quotientToInvariants A X.toSubgroup).V) : A) := rfl
    exact e1.trans (normEndo_quotOfQuot_coe hXY v)
  -- The inner factor equals `layerNormTransition hWV x` as an element of `A^V`.
  have hv : (infTransCoeffLinearEquiv A W.toSubgroup V.toSubgroup hWV
        (normToInvariants (Rep.quotientToInvariants A W.toSubgroup)
          (quotOfQuot W.toSubgroup V.toSubgroup) x))
      = layerNormTransition (A := A) hWV x := Subtype.ext (step hWV x)
  rw [hv]
  apply Subtype.ext
  rw [step hVU (layerNormTransition (A := A) hWV x),
    layerNormTransition_comp hWV hVU, step (hWV.trans hVU) x]

/-- **Composition (functoriality) of `layerNormTransitionHomology`**
(`\label{cf:flexibility}`, general-degree König fibre system, `i ≤ -2`).  For a
nested chain `W ≤ V ≤ U` of open normal subgroups and `n ≥ 1`, the two-step
homology-carrier norm transition equals the one-step transition:
`N_{U/V} ∘ N_{V/W} = N_{U/W}`.  Profinite/open-normal analogue of
`ContinuousCohomology.deflationHomology_comp_layer`, proved by the same
descent: fold each `deflationHomology` factor to a `groupHomology.map`
(`deflationHomology_as_map`), fuse via `groupHomology.map_comp`, and close with
`groupHomology_map_hom_congr` — the group-hom compatibility is the two-layer
third-isomorphism collapse `infTransEquiv_comp_mk'_mk'`, the coefficient
compatibility is `normToInvariants_layer_mul_open`. -/
-- blueprint.tex cf:flexibility (general-degree fibre system: layerNormTransitionHomology comp)
theorem layerNormTransitionHomology_comp {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) [NeZero n] :
    layerNormTransitionHomology (A := A) hWV n ≫ layerNormTransitionHomology (A := A) hVU n
      = layerNormTransitionHomology (A := A) (hWV.trans hVU) n := by
  classical
  rw [layerNormTransitionHomology, layerNormTransitionHomology, layerNormTransitionHomology,
    deflationHomology_as_map, deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp,
    ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- Group-hom compatibility: two-layer third-isomorphism collapse.
    ext x
    have hWVx := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' W.toSubgroup V.toSubgroup hWV) x
    have hVUx := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' V.toSubgroup U.toSubgroup hVU) x
    have hWUx := DFunLike.congr_fun
      (infTransEquiv_comp_mk'_mk' W.toSubgroup U.toSubgroup (hWV.trans hVU)) x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_symm, QuotientGroup.mk'_apply] at hWVx hVUx hWUx ⊢
    rw [hWVx, hVUx, hWUx]
  · -- Coefficient compatibility: layer norm multiplicativity.
    refine LinearMap.ext fun x => ?_
    exact normToInvariants_layer_mul_open hWV hVU x

-- blueprint.tex cf:flexibility (general-degree fibre system: layerNormTransitionHomology self)
-- The nested `OpenNormalSubgroup` coercions over the profinite ambient `G` make
-- the folded-`groupHomology.map` defeq/`whnf` chase heavy; the
-- `respectTransparency false` toggle lets the final `exact` match across the
-- folded profinite coercions without a budget bump.
/-- **Identity (functoriality) of `layerNormTransitionHomology`**
(`\label{cf:flexibility}`, general-degree König fibre system, `i ≤ -2`).  For the
trivial layer `V = V` the homology-carrier norm transition `N_{V/V}` is the
identity on `Hₙ(G/V, A^V)`.  This is the whole-layer analogue of
`layerNormTransition_self`: over the trivial layer `quotOfQuot V V` is trivial, so
the fused `groupHomology.map` descends to `groupHomology.map (id) (𝟙) = 𝟙`. -/
theorem layerNormTransitionHomology_self {V : OpenNormalSubgroup G} (n : ℕ) [NeZero n] :
    layerNormTransitionHomology (A := A) (le_refl (V : Subgroup G)) n
      = 𝟙 (groupHomology (Rep.quotientToInvariants A V.toSubgroup) n) := by
  -- Trivial-layer coherence: `quotOfQuot V V` is the trivial subgroup of `G/V`,
  -- so the coinflation/coefficient-norm factor `deflationHomology` and the
  -- third-isomorphism transport `infTransEquiv V V` are both identities, whence
  -- the fused `groupHomology.map` is `groupHomology.map (id) (𝟙) = 𝟙`.  This is
  -- exactly the homology-core trivial-layer identity, whose profinite variant
  -- takes the finiteness of the layer quotient (not of the ambient `G`) as a
  -- hypothesis: `deflationHomology_quotOfQuot_self_transport`.
  exact ContinuousCohomology.deflationHomology_quotOfQuot_self_transport A V.toSubgroup n

end ClassFieldTheory
