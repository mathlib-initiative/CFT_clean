/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationZero


/-!
# Part 9: the HONEST degree-`0` (Ĥ⁰/cokernel) restricted deflation — identity on `A^G`

This module supplies the **faithful** degree-`0` (Ĥ⁰) modified-deflation transition
for a norm-compatible invariant submodule family `(S_V, S_U)`, induced by the
**identity on the shared `G`-invariants `A^G`**, following
`blueprint.tex` `\label{profinite-cohom:deflation}` **clause (ii)**:

> `Ĥ⁰(G/V, A^V) → Ĥ⁰(G/U, A^U)`, under the presentations
> `Ĥ⁰(G/V, A^V) ≅ A^G / N_{G/V}A^V` and `Ĥ⁰(G/U, A^U) ≅ A^G / N_{G/U}A^U`, is
> induced by the **identity on `A^G`** — well defined because
> `N_{G/V}A^V = N_{G/U}(N_{U/V}A^V) ⊆ N_{G/U}A^U`.  **No norm** is applied in
> degree `0`.

This is the direct restricted-layer analogue of the whole-layer
`ContinuousCohomology.deflationTateZero`
(`CFT/ProfiniteCohomology/Deflation.lean`), whose degree-`0` quotient map is
`Submodule.mapQ (normSubmodule A) (normSubmodule (Rep.quotientToInvariants A U))
(invariantsInclToFixed A U) …` — the identity inclusion `A^G ↪ (A^U)^{G/U}` on
numerators.  Here, for a subrepresentation family `(S_V, S_U)`, the two Ĥ⁰
presentations share **the same** numerator `A^G = Representation.invariants A.ρ`
(the invariants of the *ambient* rep `A`, which coincide with `(A^V)^{G/V}` and
`(A^U)^{G/U}`), so the identity map is literally `LinearMap.id`, descending to the
quotient because the norm-image submodules are nested `N_{G/V}(S_V) ⊆ N_{G/U}(S_U)`.

## Why this replaces the `|Q|`-wrong leg

The existing `restrictedTateZeroSubTransition`
(`RestrictedDeflationZero.lean`) is the `Submodule.mapQ` of
`restrictedInvariantsTransition = N_{U/V}` on the norm-cokernel quotients, and its
docstring cites `profinite-cohom:deflation (ii)` — but `(ii)` is the **identity**,
not `N_{U/V}`.  On a `Q`-invariant class `N_{U/V}(a) = ∑_{s ∈ Q} s·a = |Q|·a`
(`layerNormTransition_coe_of_invariant`), so that leg is off by `|Q| = [U:V]`.
Clause `(iii)` [degree `-1`] is the one induced by the norm `N_{U/V}`; the
kernel/Ĥ⁻¹ leg `restrictedInvariantsTransition` (`= N_{U/V}`) is therefore
**correct and untouched**.

This module introduces the honest degree-`0` leg only; re-routing the downstream
`restrictedTateZeroDeflation` / `restrictedNormCokerLegTransport'` / classEq chain
onto it is child task `…-classeq-Qbug-2`.

## Main definitions

* `layerNormAmbient A U` — `N_{G/U} : A^U → A^G`, corestricted to the *ambient*
  invariants `A^G = Representation.invariants A.ρ` (its values are `G`-invariant by
  `Representation.self_norm_apply`).
* `restrictedAmbientNormSub A U S` — the norm-image submodule `N_{G/U}(S) ⊆ A^G`
  for `S ⊆ A^U` (the image of `S` under `layerNormAmbient A U`).
* `restrictedAmbientNormSub_le` / `_le_comap` — the nesting
  `N_{G/V}(S_V) ⊆ N_{G/U}(S_U)`, well-definedness of the identity leg, from
  `layerNorm_comp_normTransition` (`N_{G/U} ∘ N_{U/V} = N_{G/V}`) + `hcompat`.
* `restrictedIdTateZeroSubTransition` — the honest degree-`0` transition
  `A^G / N_{G/V}(S_V) ⟶ A^G / N_{G/U}(S_U)` induced by the identity on `A^G`,
  with `_self` and `_comp` laws (mirror of
  `restrictedTateZeroSubTransition_self` / `_comp`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section LayerNormAmbient

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (A : Rep.{u} k G)

/-- **The layer norm into the ambient invariants** `N_{G/U} : A^U → A^G`: the
finite-layer norm `layerNorm A U = Representation.norm (Rep.quotientToInvariants A U).ρ`, whose
values are `G`-invariant (`Representation.self_norm_apply` + `fixedRep_ρ_mk_coe`),
corestricted to `A^G = Representation.invariants A.ρ`.  Restricted-layer analogue
of `ContinuousCohomology.tateNormToInvariants` on the ambient rep. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_{G/U} : A^U → A^G, values G-invariant)
noncomputable def layerNormAmbient (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants A U.toSubgroup →ₗ[k] ↥(Representation.invariants A.ρ) :=
  LinearMap.codRestrict (Representation.invariants A.ρ)
    ((Representation.invariants (A.ρ.comp U.toSubgroup.subtype)).subtype.comp (layerNorm A U))
    (fun y => (Representation.mem_invariants A.ρ _).2 (fun g => by
      have hself := Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ
        (QuotientGroup.mk g) y
      have hv := congrArg Subtype.val hself
      rw [fixedRep_ρ_mk_coe] at hv
      exact hv))

/-- Underlying `A`-value of `layerNormAmbient`: the ambient layer norm `N_{G/U}`. -/
@[simp]
theorem layerNormAmbient_coe (U : OpenNormalSubgroup G) (y : Rep.quotientToInvariants A
    U.toSubgroup) :
    ((layerNormAmbient A U y : ↥(Representation.invariants A.ρ)) : A)
      = ((layerNorm A U y : Rep.quotientToInvariants A U.toSubgroup) : A) :=
  rfl

/-- **The norm-image submodule** `N_{G/U}(S) ⊆ A^G` for an invariant submodule
`S ⊆ A^U`: the image of `S` under `layerNormAmbient A U`.  Restricted-layer
analogue (inside the *ambient* `A^G`) of `ContinuousCohomology.normSubmodule`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_{G/U}(S) ⊆ A^G)
noncomputable def restrictedAmbientNormSub (U : OpenNormalSubgroup G)
    (S : Submodule k (Rep.quotientToInvariants A U.toSubgroup)) :
    Submodule k ↥(Representation.invariants A.ρ) :=
  S.map (layerNormAmbient A U)

attribute [implicit_reducible] restrictedAmbientNormSub

end LayerNormAmbient

section RestrictedAmbientNormLE

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

include hcompat in
/-- **Nesting of the norm-image submodules** `N_{G/V}(S_V) ⊆ N_{G/U}(S_U)`, the
well-definedness of the identity-induced degree-`0` deflation.  For `s ∈ S_V`,
`N_{G/V} s = N_{G/U}(N_{U/V} s)` (`layerNorm_comp_normTransition`) and
`N_{U/V} s ∈ S_U` (`hcompat`), so `N_{G/V} s ∈ N_{G/U}(S_U)`.  This is the
blueprint's `N_{G/V}A^V = N_{G/U}(N_{U/V}A^V) ⊆ N_{G/U}A^U`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_{G/V}A^V ⊆ N_{G/U}A^U)
theorem restrictedAmbientNormSub_le :
    restrictedAmbientNormSub A V SV ≤ restrictedAmbientNormSub A U SU := by
  rintro z hz
  rw [restrictedAmbientNormSub, Submodule.mem_map] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨layerNormTransition (A := A) h s, hcompat (Submodule.mem_map_of_mem hs), ?_⟩
  apply Subtype.ext
  rw [layerNormAmbient_coe, layerNormAmbient_coe]
  exact layerNorm_comp_normTransition h s

include hcompat in
/-- The `comap`-form of `restrictedAmbientNormSub_le` (through the identity map),
the well-definedness hypothesis of `Submodule.mapQ` for the identity leg. -/
theorem restrictedAmbientNormSub_le_comap :
    restrictedAmbientNormSub A V SV
      ≤ (restrictedAmbientNormSub A U SU).comap (LinearMap.id (R := k)) := by
  rw [Submodule.comap_id]
  exact restrictedAmbientNormSub_le h SV SU hcompat

end RestrictedAmbientNormLE

section RestrictedIdTateZero

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **The honest degree-`0` (Ĥ⁰/cokernel) restricted deflation**, induced by the
**identity on the shared `A^G`** (`blueprint.tex` `\label{profinite-cohom:deflation}`
clause **(ii)**): the map on the norm-cokernel quotients

  `A^G / N_{G/V}(S_V) ⟶ A^G / N_{G/U}(S_U)`

obtained as the `Submodule.mapQ` of `LinearMap.id` along the nesting
`N_{G/V}(S_V) ⊆ N_{G/U}(S_U)` (`restrictedAmbientNormSub_le_comap`).  This is the
faithful degree-`0` leg — **no** `N_{U/V}` is applied — replacing the `|Q|`-wrong
`restrictedTateZeroSubTransition` (which used `restrictedInvariantsTransition
= N_{U/V}`).  Restricted-layer analogue of
`ContinuousCohomology.deflationTateZero`'s quotient map. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree 0 (identity on A^G)
noncomputable def restrictedIdTateZeroSubTransition :
    ModuleCat.of k (↥(Representation.invariants A.ρ) ⧸ restrictedAmbientNormSub A V SV) ⟶
      ModuleCat.of k (↥(Representation.invariants A.ρ) ⧸ restrictedAmbientNormSub A U SU) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (LinearMap.id (R := k))
    (restrictedAmbientNormSub_le_comap h SV SU hcompat)

end RestrictedIdTateZero

section RestrictedIdTateZeroSelf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {U : OpenNormalSubgroup G}
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)

/-- **Identity law**: the honest degree-`0` transition `V = U`, `S_V = S_U` is the
identity (the identity on `A^G` descends to the identity on the quotient). -/
theorem restrictedIdTateZeroSubTransition_self :
    restrictedIdTateZeroSubTransition (le_refl U) SU SU hcompat = 𝟙 _ := by
  have hmapq : Submodule.mapQ (restrictedAmbientNormSub A U SU) (restrictedAmbientNormSub A U SU)
      (LinearMap.id (R := k)) (restrictedAmbientNormSub_le_comap (le_refl U) SU SU hcompat)
      = LinearMap.id := by
    refine Submodule.linearMap_qext _ ?_
    rw [Submodule.mapQ_mkQ, LinearMap.comp_id, LinearMap.id_comp]
  rw [restrictedIdTateZeroSubTransition, hmapq]
  rfl

end RestrictedIdTateZeroSelf

section RestrictedIdTateZeroComp

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

/-- **Composition law** for the honest degree-`0` transition: identity legs compose
to the identity leg (`mapQ id ∘ mapQ id = mapQ id`). -/
theorem restrictedIdTateZeroSubTransition_comp :
    restrictedIdTateZeroSubTransition hVU SV SU hcompatVU
        ≫ restrictedIdTateZeroSubTransition hUW SU SW hcompatUW
      = restrictedIdTateZeroSubTransition (hVU.trans hUW) SV SW hcompatVW := by
  rw [restrictedIdTateZeroSubTransition, restrictedIdTateZeroSubTransition,
    restrictedIdTateZeroSubTransition, ← ModuleCat.ofHom_comp, ← Submodule.mapQ_comp]

end RestrictedIdTateZeroComp

end ClassFieldTheory
