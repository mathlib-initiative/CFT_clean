/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftLES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedAcyclic

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit


/-!
# Continuous dimension shift: the degenerate LES gives a δ-isomorphism

This module is the **final assembly** of the continuous dimension-shift δ-iso
(`blueprint.tex foundations:dim-shift`, degenerate long exact sequence): for a
profinite group `G`, a discrete `G`-module `A`, a closed subgroup `H ⊆ G` and
every `i ≥ 1`, the connecting map of the *restricted* defining short exact
sequence `0 → res A → res (contInd A) → res (contShiftUp A) → 0` is an
isomorphism, so
  `Hⁱ_cont(H, res (contShiftUp A)) ≅ Hⁱ⁺¹_cont(H, res A)`.

## Argument (blueprint proof of `foundations:dim-shift`)

The defining sequence `0 → A → contInd A → contShiftUp A → 0`
(`contShiftUpShortComplex`, task `-1-3`) is short exact in `Rep k G`. Restricting
it along `H.subtype : ↥H →* G` keeps it short exact (`resFunctor` is exact), so
the continuous-cohomology long exact sequence + connecting map `δ` of task
`-1-4-1` applies over the compact group `↥H`. Since `contInd A` is continuously
acyclic over every closed subgroup (task `-1-4-2`,
`isZero_continuousCohomology_res_contInd`), the two neighbouring middle terms
`Hⁱ_cont(H, res (contInd A))` and `Hⁱ⁺¹_cont(H, res (contInd A))` vanish for
`i ≥ 1`, so `δ` is both mono and epi, hence an isomorphism
(`isIso_δ_of_isZero_continuousCohomology`).

The two vanishing facts are exactly the deliverable of the acyclicity assembly
task `-1-4-2-3` (`isZero_continuousCohomology_res_contInd`), which is landed and
wires this module together with no local `sorry`. The whole chain — LES
degeneracy, δ-iso, and the `IsZero`-transfer — is now sorry-free: the
underlying acyclicity obligations `isZero_continuousCohomology_Iobj`
(`ContinuousInducedAcyclic.lean`) and its contracting homotopy
`coindExtra_chainHomotopyId` have both landed, and
`#print axioms isIso_δ_res_contShiftUp` reports only
`propext, Classical.choice, Quot.sound` (no `sorryAx`).

## Main results

* `resContShiftUpShortComplex` / `resContShiftUpShortComplex_shortExact` — the
  restricted defining SES of `↥H`-representations and its short-exactness.
* `isIso_δ_res_contShiftUp` — the δ-isomorphism of the degenerate LES: for
  `i ≥ 1` the connecting map `δ : Hⁱ_cont(H, res (contShiftUp A)) →
  Hⁱ⁺¹_cont(H, res A)` is an isomorphism.
* `isZero_continuousCohomology_res_contShiftUp` — the `hvanish` transfer consumed
  by task `-2-1-1` deliverable 2: vanishing of `Hⁱ⁺¹_cont(H, res A)` transfers
  across the δ-iso to `Hⁱ_cont(H, res (contShiftUp A))`.

-- blueprint.tex foundations:dim-shift (degenerate LES δ-isomorphism)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The defining short exact sequence `0 → A → contInd A → contShiftUp A → 0`
(`contShiftUpShortComplex`) restricted along `H.subtype : ↥H →* G`, as a short
complex of `↥H`-representations. Its degree-`i` term at each spot is
`Rep.res H.subtype (·)` of the corresponding `G`-module.

`@[implicit_reducible]`: a transparent wrapper — `ShortComplex.map` of a known short complex along
`Rep.resFunctor`. -/
-- blueprint.tex foundations:dim-shift (restricted defining sequence)
@[implicit_reducible]
noncomputable def resContShiftUpShortComplex (A : Rep.{u} k G) (H : Subgroup G) :
    ShortComplex (Rep.{u} k ↥H) :=
  (contShiftUpShortComplex A).map (Rep.resFunctor.{u} H.subtype)

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The restricted defining sequence is short exact.** `Rep.resFunctor H.subtype`
is exact (preserves finite limits and colimits), so it sends the short exact
`contShiftUpShortComplex A` to a short exact sequence of `↥H`-representations
(`ShortComplex.ShortExact.map_of_exact`). -/
-- blueprint.tex foundations:dim-shift (restriction preserves short exactness)
theorem resContShiftUpShortComplex_shortExact (A : Rep.{u} k G) (H : Subgroup G) :
    (resContShiftUpShortComplex A H).ShortExact :=
  (contShiftUpShortComplex_shortExact A).map_of_exact (Rep.resFunctor.{u} H.subtype)

/-- **The δ-isomorphism of the degenerate continuous LES** (blueprint
`foundations:dim-shift`): for a profinite group `G`, a discrete `G`-module `A`, a
closed subgroup `H ⊆ G` and every `i ≥ 1`, the connecting map
`δ : Hⁱ_cont(H, res (contShiftUp A)) → Hⁱ⁺¹_cont(H, res A)` of the restricted
defining short exact sequence is an isomorphism.

Proof: the two neighbouring middle terms `Hⁱ_cont(H, res (contInd A))` and
`Hⁱ⁺¹_cont(H, res (contInd A))` vanish for `i ≥ 1` (continuous acyclicity of the
coinduced module over closed subgroups, task `-1-4-2` /
`isZero_continuousCohomology_res_contInd`), so `δ` is mono and epi, hence iso
(`isIso_δ_of_isZero_continuousCohomology`).

The vanishing of the two middle terms is supplied by
`isZero_continuousCohomology_res_contInd` (task `-1-4-2-3`). -/
-- blueprint.tex foundations:dim-shift (δ iso for n ≥ 1 via degenerate LES)
theorem isIso_δ_res_contShiftUp (A : Rep.{u} k G) (H : Subgroup G)
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) [CompactSpace ↥H]
    (n : ℕ) (hn : 1 ≤ n) :
    IsIso (δ (resContShiftUpShortComplex_shortExact A H)
      (isDiscrete_res (contInd A) H (isDiscrete_contInd hA)) n (n + 1) rfl) := by
  -- The middle term `res (contInd A)` is a discrete `↥H`-module: restriction of
  -- the discrete coinduced module `contInd A` (`isDiscrete_contInd` + `isDiscrete_res`).
  -- This discreteness is what the continuous-cochain short exact sequence (hence
  -- the LES connecting map `δ`) requires of its middle term.
  -- `Hⁿ_cont(H, res (contInd A)) = 0` for `n ≥ 1`: continuous acyclicity of the
  -- coinduced module over the closed subgroup `H` (task `-1-4-2-3`).
  have h₁ : IsZero (continuousCohomology n
      (discreteModel (Rep.res.{u} H.subtype (contInd A)))) :=
    isZero_continuousCohomology_res_contInd A hA H hHc n hn
  have h₂ : IsZero (continuousCohomology (n + 1)
      (discreteModel (Rep.res.{u} H.subtype (contInd A)))) :=
    isZero_continuousCohomology_res_contInd A hA H hHc (n + 1) (by omega)
  exact isIso_δ_of_isZero_continuousCohomology
    (resContShiftUpShortComplex_shortExact A H)
    (isDiscrete_res (contInd A) H (isDiscrete_contInd hA)) n h₁ h₂

/-- **`hvanish` transfer across the dimension shift** (blueprint
`foundations:dim-shift`; consumed by task `-2-1-1` deliverable 2): for a closed
subgroup `H ⊆ G` and `i ≥ 1`, vanishing of `Hⁱ⁺¹_cont(H, res A)` transfers across
the δ-isomorphism to `Hⁱ_cont(H, res (contShiftUp A))`.

This is the packaging in the `discreteModel` continuous-cohomology setting used
by the profinite route: the δ of `isIso_δ_res_contShiftUp` lives in the forgotten
(module-level) cohomology, and `isZero_forgottenContCohomology_iff` identifies
vanishing there with vanishing of the continuous cohomology of the discrete
model, so the module-level iso transfers `IsZero` between the two continuous
cohomology groups directly. -/
-- blueprint.tex foundations:dim-shift (vanishing transfer via the δ-iso)
theorem isZero_continuousCohomology_res_contShiftUp (A : Rep.{u} k G) (H : Subgroup G)
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ) (hn : 1 ≤ n)
    (h : IsZero (continuousCohomology (n + 1)
      (discreteModel (Rep.res.{u} H.subtype A)))) :
    IsZero (continuousCohomology n
      (discreteModel (Rep.res.{u} H.subtype (contShiftUp A)))) := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- The connecting map `δ : Hⁿ(H, res (contShiftUp A)) → Hⁿ⁺¹(H, res A)` is an iso.
  have := isIso_δ_res_contShiftUp A H hA hHc n hn
  set S := resContShiftUpShortComplex A H with hS
  -- `Hⁿ⁺¹_cont(H, res A) = 0` at the forgotten (module) level (`S.X₁ = res A`).
  have hz1 : IsZero ((forgottenContCohomologyFunctor (n + 1)).obj S.X₁) :=
    (isZero_forgottenContCohomology_iff (n + 1) S.X₁).2 h
  -- Transport across the module-level δ-iso: `S.X₃ = res (contShiftUp A)`.
  have hz3 : IsZero ((forgottenContCohomologyFunctor n).obj S.X₃) :=
    IsZero.of_iso hz1 (asIso (δ (resContShiftUpShortComplex_shortExact A H)
      (isDiscrete_res (contInd A) H (isDiscrete_contInd hA)) n (n + 1) rfl))
  -- Back to the continuous cohomology of the discrete model.
  exact (isZero_forgottenContCohomology_iff n S.X₃).1 hz3

/-- **The `hvanish` transfer in quantified form** (task `-2-1-1` deliverable 2):
from the intermediate-vanishing hypothesis for `A` at degrees `1 ≤ i < m + 1`
(vanishing of `Hⁱ_cont(H, res A)` on the discrete model) derive the shifted
hypothesis for `contShiftUp A` at degrees `1 ≤ i < m`. This is the exact shape
the colimit-level dimension-shift step consumes: it feeds the inductive step
the shifted `hvanish` for the coinduced dimension shift.

Proof: fix `i` with `1 ≤ i < m`; then `1 ≤ i + 1 < m + 1`, so `hvanish (i + 1)`
gives `Hⁱ⁺¹_cont(H, res A) = 0`, and the per-degree δ-iso transfer
`isZero_continuousCohomology_res_contShiftUp` moves this to
`Hⁱ_cont(H, res (contShiftUp A)) = 0`. -/
-- blueprint.tex foundations:dim-shift (quantified vanishing transfer)
theorem hvanish_contShiftUp_transfer (A : Rep.{u} k G) (H : Subgroup G)
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (m : ℕ)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < m + 1 →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res.{u} H.subtype A)))) :
    ∀ i : ℕ, 1 ≤ i → i < m →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res.{u} H.subtype (contShiftUp A)))) := by
  intro i hi him
  exact isZero_continuousCohomology_res_contShiftUp A H hA hHc i hi
    (hvanish (i + 1) (by omega) (by omega))

end ContinuousCohomology
