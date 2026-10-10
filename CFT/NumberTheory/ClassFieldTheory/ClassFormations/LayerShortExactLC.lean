/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact


/-!
# UD-free finite-layer fixed-point SES and seam-class = layer-connecting bridge

`\label{cf:tate-les-lc}`(ii).  This module provides the **UD-free** (no global
trivializing subgroup) replacements for the two ingredients the finite-layer
both-positive seam δ-Leibniz needs from `LayerShortExact.lean` /
`TateDeltaZeroConcrete.lean`:

* `layerShortExact` (`CFT/ProfiniteCohomology/LayerShortExact.lean`) requires a
  global open normal `U₀` fixing *all three* modules of the short exact sequence,
  so that below `U₀` the invariants functor `(·)^V` is the identity and hence
  exact.  For the level-compact torsion dual `S := groupCohomology.dualSC SA C = Hom(SA, C)`
  no such `U₀` exists, so `layerShortExact` is un-instantiable.
* `seamLayerClass_eq_layerConnecting` (`TateDeltaZeroConcrete.lean`) — the bridge
  from the per-layer seam class back to a `groupCohomology.δ` connecting map —
  obtains its layer SES from `layerShortExact` and so inherits the same `U₀`
  requirement.

The replacements here take the layer short-exactness **abstractly** as a
hypothesis (Deliverable 2), and supply it — for a *level-compact* SES with
continuous fixed maps and `UNSurjHyp` — **cofinally** rather than at every layer
(Deliverable 1).  Unlike `layerShortExact`, the fixed-point layer sequence
`0 → X₁^W → X₂^W → X₃^W → 0` is *not* short exact at every open normal `W`: the
invariants functor is only left exact in general, and surjectivity of
`X₂^W → X₃^W` (the `epi_g` obstruction, measured by `H¹(W, X₁)`) fails at coarse
`W`.  Level-compactness + `UNSurjHyp` supply that surjectivity on a cofinal
system of `W` (blueprint.tex `cf:tate-les-lc`(ii) / `profinite-cohom:tate-les`).

## Main results

* `layerShortExactLC_of_epi` — the fixed-point layer short complex is short exact
  at any `W` where the induced map `X₂^W → X₃^W` is epi (mono/middle-exactness are
  the general left-exactness of `(·)^W`; only `epi_g` is the extra input).
* `exists_epi_invariantsLayer` — cofinal existence of an open normal `W ≤ W₀` at
  which `X₂^W → X₃^W` is epi, supplied by the **explicit** cofinal
  `H¹(W, res X₁)`-vanishing datum `hH1` (the honest right-exactness input; see the
  design correction below).
* `layerShortExactLC` — Deliverable 1: for any lower bound `W₀`, a `W ≤ W₀` at
  which the fixed-point layer SES holds.
* `seamLayerClass_eq_layerConnectingLC` — Deliverable 2: the per-layer seam class
  equals `iso.inv (δ …)` of the ordinary group-cohomology connecting map of the
  layer SES `hSWe` (taken abstractly), mirroring
  `seamLayerClass_eq_layerConnecting` with `layerShortExact … U₀ …` replaced by
  the abstract `hSWe`.

-- blueprint.tex cf:tate-les-lc (ii) (UD-free finite-layer fixed-point SES + seam bridge)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Deliverable 1 — UD-free finite-layer fixed-point short-exactness -/

section LayerSES

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Fixed-point layer short-exactness from surjectivity at `W`.** The
invariants functor `(·)^W = Rep.quotientToInvariantsFunctor W` is left exact, so
`mono_f` and middle exactness of the mapped complex are automatic
(`quotientToInvariantsFunctor_map_mono_f`, `quotientToInvariantsFunctor_map_exact`);
the *only* extra input for short-exactness is that the induced map
`X₂^W → X₃^W` is an epimorphism.  This is the UD-free layer SES: no global
trivializing `U₀` is used — short-exactness at `W` is derived directly from
`epi` of the layer map at `W`. -/
-- blueprint.tex cf:tate-les-lc(ii) (fixed-point layer SES; `(·)^W` left exact, epi_g the input)
theorem layerShortExactLC_of_epi {Sc : ShortComplex (Rep k G)} (hSE : Sc.ShortExact)
    (W : OpenNormalSubgroup G)
    (hepi : Epi (Sc.map (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).g) :
    (Sc.map (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).ShortExact where
  exact := quotientToInvariantsFunctor_map_exact hSE (W : Subgroup G)
  mono_f := quotientToInvariantsFunctor_map_mono_f hSE (W : Subgroup G)
  epi_g := hepi

omit [TotallyDisconnectedSpace G] in
/-- **Cofinal surjectivity of the fixed-point layer map** (the right-exactness
core of Deliverable 1).  For a level-compact short exact sequence, given an
**explicit** cofinal `H¹(W, res X₁)`-vanishing datum `hH1`, the induced map
`X₂^W → X₃^W` is an epimorphism on a cofinal system of open normal `W`: for any
lower bound `W₀` there is an open normal `W ≤ W₀` at which it is epi.

**Design correction (task `dual-5-3-1-1-6-1-1-2-1-1-2`).**  The original scaffold
claimed this epi *from level-compactness + `UNSurjHyp` alone*; that is
**unprovable** (established by `dual-5-3-1-1-6-1-1-2-1-1-1`).  Surjectivity of the
invariants-layer map `X₂^W → X₃^W` is *exactly* the vanishing of the connecting
map `X₃^W → H¹(W, res X₁)` (the invariants cokernel injects into `H¹(W, res X₁)`,
`RelativeTNDimShift.invariantsCokernelToH1_injective`); `A ↦ A^W` is only *left*
exact over a general `CommRing`, so this fails without an `H¹`-vanishing input.
Level-compactness (compact-Hausdorff layers only) does **not** force `H¹(W,·) = 0`
— e.g. the circle `ℝ/ℤ` is level-compact with `H¹(W, ℝ/ℤ) = Hom(W, ℝ/ℤ) ≠ 0`
for every open `W` — and `UNSurjHyp` constrains only the universal-norm submodule
`\UN_W`, not the full fixed points (the claim that it yields invariants-level
surjectivity was refuted in `UNResidualLayerZeroNormSurj.lean`).  This matches the
blueprint: the surjectivity in `cf:tate-les-lc`(ii) is "carried as an explicit
assumption" (Remark `cf:tate-les-lc-surj`), *not* derived from right-exactness of
`U`-invariants, which "fails".  So the honest fix is to take that input
explicitly, here as the *continuous* `H¹`-vanishing datum `hH1`, and discharge the
epi through `ContinuousInvariantsShortExact.epi_invariantsMidMap_of_contH1_isZero`,
the general-ShortComplex continuous invariants-epi lemma (task
`dual-5-3-1-1-6-1-1-2-contepi`).

**Continuous, not abstract, cohomology (task `dual-5-3-1-1-6-1-1-2-contepi`).**
The obstruction is spelled as CONTINUOUS cohomology
`H¹_cont(↥W, res X₁) = IsZero ((continuousCohomology k ↥W 1).obj (discreteModel
(Rep.res W.subtype X₁)))`, **not** abstract `groupCohomology (Rep.res W.subtype X₁)
1`.  Here `↥W` is an open (hence infinite, for infinite `G`) subgroup of the
profinite `G`; the invariants-epi obstruction cocycle for a discrete module is
continuous, so it lives in continuous cohomology, and abstract `groupCohomology`
vanishing over the infinite `↥W` is strictly stronger and generally false (see
`ContinuousInvariantsShortExact.lean`).  The middle-term discreteness needed by
the continuous epi lemma is supplied by `hLC₂.isDiscrete` (a level-compact module
is discrete); `↥W` is closed via `OpenSubgroup.isClosed`.

The ambient `IsLevelCompact`/`IsContinuousFixedMap`/`UNSurjHyp` hypotheses are
retained as the level-compact context in which `cf:tate-les-lc` operates and to
keep Deliverable-1's shape; the epi itself is supplied by `hH1`.

NOTE for the consumer (`dual-5-3-1-1-6-1-1-2-1`): the full invariants-layer SES
`0 → X₁^W → X₂^W → X₃^W → 0` is *not* the sequence the blueprint forms in
`cf:tate-les-lc` — it forms the `\UN` column `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`
(`unSurjColumn_shortExact`), whose surjectivity the dual discharges via
`\UN_U(C)`-divisibility (`Ext¹_ℤ(A, \UN_U C) = 0`).  If the dual application
`S := groupCohomology.dualSC SA C` cannot supply cofinal `H¹(W, res S.X₁)`-vanishing on
invariants, the seam bridge must be re-routed through that `\UN` column instead of
the invariants layer SES (design option (b) of `dual-5-3-1-1-6-1-1-2-1-1-2`). -/
-- blueprint.tex cf:tate-les-lc(ii)/cf:tate-les-lc-surj (invariants epi via explicit contH¹=0)
theorem exists_epi_invariantsLayer [TopologicalSpace k] [DiscreteTopology k]
    {Sc : ShortComplex (Rep.{u} k G)} (hSE : Sc.ShortExact)
    (hLC₁ : IsLevelCompact Sc.X₁) (hLC₂ : IsLevelCompact Sc.X₂) (hLC₃ : IsLevelCompact Sc.X₃)
    (_hcf : IsContinuousFixedMap hLC₁ hLC₂ Sc.f) (_hcg : IsContinuousFixedMap hLC₂ hLC₃ Sc.g)
    (_hUN : UNSurjHyp Sc.X₂ Sc.X₃ Sc.g)
    (hH1 : ∀ W₀ : OpenNormalSubgroup G, ∃ W : OpenNormalSubgroup G,
        (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
        IsZero (continuousCohomology 1
          (discreteModel (Rep.res (W : Subgroup G).subtype Sc.X₁))))
    (W₀ : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
      Epi (Sc.map (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).g := by
  obtain ⟨W, hW, h1⟩ := hH1 W₀
  exact ⟨W, hW, epi_invariantsMidMap_of_contH1_isZero hSE (W : Subgroup G)
    W.toOpenSubgroup.isClosed hLC₂.isDiscrete h1⟩

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 1: UD-free finite-layer fixed-point short-exactness.** For a
level-compact short exact sequence `Sc` with continuous fixed maps and
`UNSurjHyp`, and any open normal lower bound `W₀`, there is an open normal
`W ≤ W₀` at which the fixed-point layer short complex
`Sc.map (Rep.quotientToInvariantsFunctor W)` is short exact.  This is the UD-free
replacement for `layerShortExact`: it uses no global trivializing `U₀`, and — as
the fixed-point functor is only left exact — holds only cofinally, at a suitably
fine `W` (supplied by `exists_epi_invariantsLayer` from the explicit cofinal
`H¹(W, res X₁)`-vanishing datum `hH1`; see the design correction on
`exists_epi_invariantsLayer`), not at every layer. -/
-- blueprint.tex cf:tate-les-lc(ii) (UD-free layer SES: short exact at a suitably fine `W`)
theorem layerShortExactLC [TopologicalSpace k] [DiscreteTopology k]
    {Sc : ShortComplex (Rep.{u} k G)} (hSE : Sc.ShortExact)
    (hLC₁ : IsLevelCompact Sc.X₁) (hLC₂ : IsLevelCompact Sc.X₂) (hLC₃ : IsLevelCompact Sc.X₃)
    (hcf : IsContinuousFixedMap hLC₁ hLC₂ Sc.f) (hcg : IsContinuousFixedMap hLC₂ hLC₃ Sc.g)
    (hUN : UNSurjHyp Sc.X₂ Sc.X₃ Sc.g)
    (hH1 : ∀ W₀ : OpenNormalSubgroup G, ∃ W : OpenNormalSubgroup G,
        (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
        IsZero (continuousCohomology 1
          (discreteModel (Rep.res (W : Subgroup G).subtype Sc.X₁))))
    (W₀ : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
      (Sc.map (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).ShortExact := by
  obtain ⟨W, hW, hepi⟩ :=
    exists_epi_invariantsLayer hSE hLC₁ hLC₂ hLC₃ hcf hcg hUN hH1 W₀
  exact ⟨W, hW, layerShortExactLC_of_epi hSE W hepi⟩

end LayerSES

/-! ## Deliverable 2 — UD-free `seamLayerClass = layerConnecting` -/

section SeamLC

variable {A' A A'' : Rep k G}

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 2: UD-free seam class = ordinary connecting map.** The UD-free
analog of `seamLayerClass_eq_layerConnecting` (`TateDeltaZeroConcrete.lean`): with
the fixed-point layer short-exactness `hSWe` taken **abstractly** as a hypothesis
(from `layerShortExactLC`, no trivializing `U₀`), the per-layer seam class equals
`iso.inv` of the ordinary group-cohomology connecting map `δ` of `hSWe` applied to
the `H⁰`-class of the `G`-fixed image `j(m)`.

The proof mirrors `seamLayerClass_eq_layerConnecting` verbatim: its body only uses
the layer SES as an abstract `Sc.ShortExact` (via `δ₀_apply`, `d₀₁`,
`seamPre_spec`), so every use of `layerShortExact … U₀ …` is replaced by the
abstract `hSWe`. -/
-- blueprint.tex cf:tate-les-lc(ii) (finite-layer seam class = iso.inv (δ_W [j m]), UD-free)
theorem seamLayerClass_eq_layerConnectingLC (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (W : OpenNormalSubgroup G)
    (hSWe : ((ShortComplex.mk i j hij).map
        (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))).ShortExact)
    (m : A.V) (hmW : m ∈ invariants (A.ρ.comp (W : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    seamLayerClass i j hexact hmono W m hmW hfix
      = (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants A' (W : Subgroup G)) 1).inv
          (groupCohomology.δ hSWe 0 1 rfl
            ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv
              (seamConnectingInvariant j W m hmW hfix))) := by
  -- The finite-layer fixed-point SES on `Rep k (G ⧸ W)` (taken abstractly as `hSWe`).
  set Sc : ShortComplex (Rep k (G ⧸ (W : Subgroup G))) :=
    (ShortComplex.mk i j hij).map (Rep.quotientToInvariantsFunctor (k := k) (W : Subgroup G))
    with hScdef
  -- The seam cochain, as the connecting cochain `x` for `δ₀_apply`.
  set x : (G ⧸ (W : Subgroup G)) → (Rep.quotientToInvariants A' (W : Subgroup G)).V :=
    seamCocycleFun i j hexact hmono W m hmW hfix with hxdef
  -- `x` is the connecting cochain: `i ∘ x = d₀₁ (Aᵂ) ⟨m,hmW⟩` (this is `seamPre_spec`).
  have hx : Sc.f.hom ∘ x = groupCohomology.d₀₁ Sc.X₂ ⟨m, hmW⟩ := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      -- both underlying `A`-values are `A.ρ g m − m` (via `seamPre_spec`)
      change i.hom.toLinearMap (seamPre i j hexact m hfix g) = A.ρ g m - m
      exact seamPre_spec i j hexact m hfix g
  rw [seamLayerClass]
  congr 1
  -- Reduce to the group-cohomology connecting identity `δ₀_apply`.
  refine Eq.trans ?_ (groupCohomology.δ₀_apply hSWe
    (seamConnectingInvariant j W m hmW hfix) ⟨m, hmW⟩ rfl x hx).symm
  -- The seam cocycle equals the connecting cocycle `⟨x, …⟩` (same underlying function).
  congr 1

end SeamLC

end ClassFieldTheory
