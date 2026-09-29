/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Profinite

/-!
# Continuous set-sections of surjections of profinite additive groups

This module records the standard **continuous-section** theorem for profinite
groups, phrased additively for the level-compact Tate coefficient modules:

> A continuous surjective additive-group homomorphism `f : M → N` between compact
> Hausdorff totally-disconnected (profinite) topological additive groups admits a
> continuous *set-theoretic* section `s : N → M` (a continuous map, not
> necessarily additive) with `f ∘ s = id`.

It is the compact-module prerequisite behind the Tate `tateδ` continuity engine:
the blueprint's assertion (`\label{cf:tate-les-lc}`(i), blueprint.tex
~7250–7356) that *sections of surjections of compact modules are continuous*.

## Why this is a genuine theorem (not automatic)

A general continuous surjection of compact Hausdorff spaces need **not** admit a
continuous section (there are counterexamples already for compact metric
spaces). What makes the section exist here is the *profinite group* structure:
the classical fact that every continuous epimorphism of profinite groups splits
continuously as a map of topological spaces (equivalently, admits a continuous
transversal). The section is only set-theoretic — it is generally **not** an
additive homomorphism, since the extension `0 → ker f → M → N → 0` need not
split as groups.

## Provenance / citation

This is a named standard result:

* Serre, *Galois Cohomology*, I §1.2, Prop. 1 (existence of a continuous
  section of a profinite surjection);
* Ribes–Zalesskii, *Profinite Groups* (2nd ed.), Prop. 2.2.2.

## Reuse audit (Mathlib-absent)

Searched: `Mathlib/Topology/Category/Profinite/{Projective,EffectiveEpi}.lean`
(projectives in `Profinite` are the extremally disconnected spaces, so a general
profinite object is *not* projective — this does not give the section),
`Mathlib/Topology/Algebra/ClopenNhdofOne.lean` and the profinite-group category,
and for `Continuous`/`Function.RightInverse` section lemmas throughout
`Mathlib/Topology`. Mathlib has no continuous-section-of-profinite-surjection
lemma. The naive route "assemble a section as a cofiltered limit of finite-level
sections" fails: continuous (locally constant) sections do **not** form a closed
subset of the pointwise-limit space, and the finite-level sections `N/f(U) →
M/U` do not descend along the transition maps (they refine the *wrong* way), so
`nonempty_sections_of_finite_cofiltered_system` does not apply directly. The
actual proof is the transfinite/Zorn refinement of Serre / Ribes–Zalesskii.

Per `SOURCE.md` sorry-policy clause 2 (genuinely external and Mathlib-absent
standard fact, invoked as such by the blueprint) it is stated faithfully and
closed with a `cited` sorry, matching the existing repository invocation
`CFT/Foundations/ExtensionClassification.lean`
(`nonempty_continuousNormalizedSection_of_finite_kernel`).
-/

namespace CFT.ClassFormations

universe u v

/-- **Continuous set-section of a surjection of profinite additive groups**
(blueprint `cf:tate-les-lc`(i), blueprint.tex ~7250–7356: "sections of
surjections of compact modules are continuous").

Let `M`, `N` be compact Hausdorff totally-disconnected (profinite) topological
additive groups and `f : M →+ N` a continuous surjective additive-group
homomorphism. Then `f` admits a continuous set-theoretic section: a continuous
map `s : N → M` (not required to be additive) with `f (s y) = y` for all `y`,
i.e. `Function.RightInverse s f`.

This is the classical continuous-splitting theorem for profinite groups
(Serre, *Galois Cohomology* I §1.2 Prop. 1; Ribes–Zalesskii, *Profinite Groups*
Prop. 2.2.2); it is not in Mathlib and, per `SOURCE.md` clause 2, is closed with
a `cited` sorry. -/
-- blueprint.tex cf:tate-les-lc(i) (continuous sections of surjections of compact modules)
theorem exists_continuous_section_of_surjective_profinite
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]
    {N : Type v} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N]
    (f : M →+ N) (hf : Continuous f) (hsurj : Function.Surjective f) :
    ∃ s : N → M, Continuous s ∧ Function.RightInverse s f :=
  -- A continuous surjection of profinite additive groups admits a continuous
  -- set-theoretic section: standard fact about profinite groups, invoked
  -- without proof by the blueprint, not in Mathlib.
  -- Serre, Galois Cohomology I.1.2 Prop. 1; Ribes-Zalesskii, Profinite Groups 2.2.2.
  sorry -- cited: continuous sections of surjections of profinite groups exist

end CFT.ClassFormations
