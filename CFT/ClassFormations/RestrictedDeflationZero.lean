/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.DegreeZeroFlexibility

/-!
# Part 9: the standalone degree-`0` modified deflation on an invariant submodule family

This module supplies the **standalone** degree-`0` residual *transition*
coefficient `N_{U/V}` for an *arbitrary* invariant submodule family — the
degree-`0` analogue of the standalone `restrictedDeflationTransition`
(degree `i ≤ -1`) of `RestrictedDeflationTransition.lean`.

NOTE (tasks `…-hyp-1-1`/determ-1, confirmed by determ-2 and confined by the
hyp-1 DELETE re-route in `…-hyp-1-2`/`…-hyp-1-3`): despite the historical name
`restrictedTateZeroDeflation`, the degree-`0` map defined here is NOT the
blueprint degree-`0` modified deflation deflation(ii) — deflation(ii) is the
IDENTITY on `A^G`, whereas this map is the norm transition `N_{U/V}` and is off
by `|Q| = [U:V]` as a deflation (ℤ/4 and ℤ/2×ℤ/2 refutations of the retired
`classEqStep4Membership`). It must NEVER be used as the degree-`0` leg of a
δ-boundary / deflation-compatibility square. Its faithful roles are: (a) the
i ≤ -1 kernel/Ĥ⁻¹ leg (blueprint deflation(iii), cf:flexibility i≤-1 scope), and
(b) the transition-agnostic middle-node flexibility-diagram limit functor feeding
the cofiltered-limit exactness engine (`TateLESLimitExactInputZero`), where
faithfulness-as-a-deflation is irrelevant. The blueprint-faithful degree-`0`
boundary δ is the snake `tateδZeroSnake`, consumed exclusively by the final LES.

The degree-`0` machinery of `CFT/ClassFormations/DegreeZeroFlexibility.lean`
(`residualInvariantsTransition`, `residualNormSubmodule_le_comap`,
`tateZeroSubTransition`) is written as *methods on a `FlexibleFamily`* and never
uses the flexibility field `univNorm_le`.  Some callers (e.g. the flattened
residual `unResidualFixed A A'' j U`, whose flexibility field fails there) can
supply a norm-compatible invariant submodule family without a full
`FlexibleFamily`/`UNFlexibleFamily` instance.  This module re-exposes exactly the
degree-`0` deflation, parametrised only by the data
`{V U} (h : V ≤ U)`, `SV`, `SU`, `hV`, `hU`, `hcompat` used by
`restrictedNormTransition`.

## Main definitions

* `restrictedInvariantsTransition` — the residual-invariants norm transition
  `(subrep SV)^{G/V} →ₗ (subrep SU)^{G/U}` (mirror `residualInvariantsTransition`),
  with `_coe`, `_self`, `_comp`.
* `restrictedNormSubmodule_le_comap` — well-definedness of the `Submodule.mapQ`
  (mirror `residualNormSubmodule_le_comap`).
* `restrictedTateZeroSubTransition` — the degree-`0` transition on the
  norm-cokernel quotients (mirror `tateZeroSubTransition`), with `_self`, `_comp`.
* `restrictedTateZeroDeflation` — the map `Ĥ⁰(subrep SV) ⟶ Ĥ⁰(subrep SU)`,
  conjugating `restrictedTateZeroSubTransition` by
  `CFT.ProfiniteCohomology.tateCohomologyZeroIso` (mirror
  `unResidualTateZeroDeflation`), with `_layerIso` and `tateZeroπ_comp_…`.
* `restrictedTateZeroDeflation_naturality` — the degree-`0` analogue of
  `restrictedDeflationTransition_naturality`.

## Reuse

We reuse `restrictedNormTransition` / `restrictedNormTransition_coe` /
`restrictedNormTransition_comp` / `norm_subrepresentation_coe`
(`RestrictedDeflation.lean`), `layerNormTransition_coe_of_invariant`
(`DegreeZeroFlexibility.lean`), `layerNorm_comp_normTransition`,
`layerNormTransition_ρ`, `layerNormTransition_self`, `layerNormTransition_comp`,
and `CFT.ProfiniteCohomology.{tateCohomologyZeroIso, tateZeroπ, normSubmodule,
tateNormToInvariants}`, mirroring `DegreeZeroFlexibility.lean` /
`UNSurjectivityColumnBoundaryConeZero.lean` verbatim on a standalone family.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

universe u

section RestrictedInvariants

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **Equivariance of the restricted norm transition** through `G/V → G/U` (from
`layerNormTransition_ρ`); hence `N_{U/V}` carries `G/V`-invariants into
`G/U`-invariants.  Standalone mirror of `residualNormTransitionMap_ρ`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation, N_{U/V} equivariant)
theorem restrictedNormTransition_ρ (g : G)
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    restrictedNormTransition h SV SU hV hU hcompat
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
            (QuotientGroup.mk g) x)
      = (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
          (QuotientGroup.mk g)
          (restrictedNormTransition h SV SU hV hU hcompat x) := by
  apply Subtype.ext
  rw [restrictedNormTransition_coe]
  change layerNormTransition (A := A) h
      ((Rep.quotientToInvariants A V.toSubgroup).ρ (QuotientGroup.mk g) (x.1 :
          Rep.quotientToInvariants A V.toSubgroup))
    = ((Rep.quotientToInvariants A U.toSubgroup).ρ (QuotientGroup.mk g)
        ((restrictedNormTransition h SV SU hV hU hcompat x).1 : Rep.quotientToInvariants A
            U.toSubgroup))
  rw [restrictedNormTransition_coe, layerNormTransition_ρ]

/-- **The residual invariants norm transition** `(subrep SV)^{G/V} → (subrep SU)^{G/U}`
for `V ≤ U`: the corestriction to the invariants of `restrictedNormTransition`.
Standalone mirror of `residualInvariantsTransition`.

CORRECTION (task `…-hyp-1-1`, per determ-1): this is the invariants transition
coefficient `N_{U/V}`, NOT the blueprint degree-`0` modified deflation
deflation(ii) (the IDENTITY on `A^G`); it is off by `|Q|` as a deflation and is
kept only as the flexibility-diagram transition coefficient. -/
-- blueprint.tex cf:tate-les-lc (invariants transition coefficient N_{U/V}; NOT deflation(ii))
noncomputable def restrictedInvariantsTransition :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.invariants →ₗ[k]
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ.invariants :=
  (restrictedNormTransition h SV SU hV hU hcompat).restrict (fun x hx => by
    rw [Representation.mem_invariants] at hx ⊢
    intro g
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
    conv_rhs => rw [← hx (QuotientGroup.mk g')]
    rw [restrictedNormTransition_ρ])

/-- **Underlying value of the residual invariants norm transition.** -/
theorem restrictedInvariantsTransition_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.invariants) :
    (restrictedInvariantsTransition h SV SU hV hU hcompat x).1
      = restrictedNormTransition h SV SU hV hU hcompat x.1 :=
  rfl

end RestrictedInvariants

section RestrictedInvariantsSelf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {U : OpenNormalSubgroup G}
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)

/-- **Self law**: `N_{U/U} = id` on the residual invariants. -/
theorem restrictedInvariantsTransition_self :
    restrictedInvariantsTransition (le_refl U) SU SU hU hU hcompat = LinearMap.id := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [restrictedInvariantsTransition_coe, LinearMap.id_apply]
  apply Subtype.ext
  rw [restrictedNormTransition_coe]
  exact layerNormTransition_self x.1.1

end RestrictedInvariantsSelf

section RestrictedInvariantsComp

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

/-- **Composition law** for the residual invariants norm transition. -/
theorem restrictedInvariantsTransition_comp :
    (restrictedInvariantsTransition hUW SU SW hU hW hcompatUW).comp
        (restrictedInvariantsTransition hVU SV SU hV hU hcompatVU)
      = restrictedInvariantsTransition (hVU.trans hUW) SV SW hV hW hcompatVW := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  rw [LinearMap.comp_apply, restrictedInvariantsTransition_coe,
    restrictedInvariantsTransition_coe, restrictedInvariantsTransition_coe]
  apply Subtype.ext
  rw [restrictedNormTransition_coe, restrictedNormTransition_coe,
    restrictedNormTransition_coe]
  exact layerNormTransition_comp hVU hUW x.1.1

end RestrictedInvariantsComp

section RestrictedNormSubmodule

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- Underlying value of the restricted norm on `subrep SU`: the ambient layer
norm `N_{G/U} = layerNorm A U` (`norm_subrepresentation_coe`). -/
theorem restrictedRep_norm_coe
    (y : (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V) :
    ((Representation.norm (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
        y).1
        : Rep.quotientToInvariants A U.toSubgroup)
      = layerNorm A U y.1 :=
  norm_subrepresentation_coe (Rep.quotientToInvariants A U.toSubgroup) SU hU y

/-- **Well-definedness of the degree-`0` modified deflation.**  `N_{U/V}` carries
the norm submodule `N_{G/V}(SV)` into `N_{G/U}(SU)`.  Standalone mirror of
`residualNormSubmodule_le_comap`. -/
-- blueprint.tex cf:tate-les-lc (degree-0 modified deflation)
-- blueprint.tex profinite-cohom:deflation (ii)
theorem restrictedNormSubmodule_le_comap :
    CFT.ProfiniteCohomology.normSubmodule
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      ≤ (CFT.ProfiniteCohomology.normSubmodule
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).comap
          (restrictedInvariantsTransition h SV SU hV hU hcompat) := by
  intro z hz
  rw [CFT.ProfiniteCohomology.normSubmodule, LinearMap.mem_range] at hz
  obtain ⟨w, rfl⟩ := hz
  rw [Submodule.mem_comap, CFT.ProfiniteCohomology.normSubmodule, LinearMap.mem_range]
  set c : ℕ := Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) with hc
  set m := restrictedNormTransition h SV SU hV hU hcompat w with hm
  refine ⟨c • m, ?_⟩
  have hz_inv : ((layerNorm A V (w.1 : Rep.quotientToInvariants A V.toSubgroup) :
      Rep.quotientToInvariants A V.toSubgroup) : A)
      ∈ Representation.invariants A.ρ := by
    rw [Representation.mem_invariants]
    intro g
    have hself := Representation.self_norm_apply (Rep.quotientToInvariants A V.toSubgroup).ρ
      (QuotientGroup.mk g) (w.1 : Rep.quotientToInvariants A V.toSubgroup)
    have hv := congrArg Subtype.val hself
    rw [fixedRep_ρ_mk_coe] at hv
    exact hv
  apply Subtype.ext
  change (CFT.ProfiniteCohomology.tateNormToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) (c • m)).1
    = (restrictedInvariantsTransition h SV SU hV hU hcompat
        (CFT.ProfiniteCohomology.tateNormToInvariants
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) w)).1
  rw [restrictedInvariantsTransition_coe]
  change (Representation.norm (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
      hU).ρ (c • m))
    = restrictedNormTransition h SV SU hV hU hcompat
        (Representation.norm (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
            hV).ρ w)
  apply Subtype.ext
  rw [restrictedRep_norm_coe, restrictedNormTransition_coe, restrictedRep_norm_coe]
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_nsmul, hm, restrictedNormTransition_coe, map_nsmul,
    AddSubmonoidClass.coe_nsmul, layerNorm_comp_normTransition h,
    layerNormTransition_coe_of_invariant A h _ hz_inv, hc]

/-- **The standalone degree-`0` modified-deflation transition** on the
norm-cokernel quotients `(subrep S·)^{G/·} / N_{G/·}(S·)`, for `V ≤ U`: the
`Submodule.mapQ` of `restrictedInvariantsTransition`.  Standalone mirror of
`tateZeroSubTransition`. -/
-- blueprint.tex cf:tate-les-lc (terminal segment at Θ⁰; degree-0 modified deflation)
-- blueprint.tex profinite-cohom:deflation (ii)
noncomputable def restrictedTateZeroSubTransition :
    ModuleCat.of k ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV).ρ.invariants ⧸
        CFT.ProfiniteCohomology.normSubmodule
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) ⟶
      ModuleCat.of k ((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
          hU).ρ.invariants ⧸
        CFT.ProfiniteCohomology.normSubmodule
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _ (restrictedInvariantsTransition h SV SU hV hU hcompat)
    (restrictedNormSubmodule_le_comap h SV SU hV hU hcompat)

end RestrictedNormSubmodule

section RestrictedTateZeroSelf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {U : OpenNormalSubgroup G}
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)

/-- **Identity law** for the degree-`0` transition. -/
theorem restrictedTateZeroSubTransition_self :
    restrictedTateZeroSubTransition (le_refl U) SU SU hU hU hcompat = 𝟙 _ := by
  have hmapq : Submodule.mapQ _ _ (restrictedInvariantsTransition (le_refl U) SU SU hU hU hcompat)
      (restrictedNormSubmodule_le_comap (le_refl U) SU SU hU hU hcompat) = LinearMap.id := by
    refine Submodule.linearMap_qext _ ?_
    rw [Submodule.mapQ_mkQ, restrictedInvariantsTransition_self, LinearMap.comp_id,
      LinearMap.id_comp]
  rw [restrictedTateZeroSubTransition, hmapq]
  rfl

end RestrictedTateZeroSelf

section RestrictedTateZeroComp

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

-- The `Submodule.mapQ_comp` collapse over the verbose subrepresentation types is
-- heartbeat-heavy; raise the limit (mirrors `tateZeroSubTransition_comp`).
/-- **Composition law** for the degree-`0` transition. -/
theorem restrictedTateZeroSubTransition_comp :
    restrictedTateZeroSubTransition hVU SV SU hV hU hcompatVU
        ≫ restrictedTateZeroSubTransition hUW SU SW hU hW hcompatUW
      = restrictedTateZeroSubTransition (hVU.trans hUW) SV SW hV hW hcompatVW := by
  rw [restrictedTateZeroSubTransition, restrictedTateZeroSubTransition,
    restrictedTateZeroSubTransition, ← ModuleCat.ofHom_comp, ← Submodule.mapQ_comp]
  congr 1
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ,
    restrictedInvariantsTransition_comp hVU hUW SV SU SW hV hU hW hcompatVU hcompatUW hcompatVW]

end RestrictedTateZeroComp

section RestrictedTateZeroDeflation

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **The standalone degree-`0` restricted transition coefficient `N_{U/V}`** on
Tate cohomology `Ĥ⁰(subrep SV) ⟶ Ĥ⁰(subrep SU)`: conjugate
`restrictedTateZeroSubTransition` by `tateCohomologyZeroIso`.  Standalone mirror of
`unResidualTateZeroDeflation`.

CORRECTION (task `…-hyp-1-1`, per determ-1): this is NOT the blueprint degree-`0`
modified deflation deflation(ii) (which is the IDENTITY on `A^G`).  As a
deflation it is off by `|Q| = [U:V]` (the ℤ/4 refutation of
`classEqStep4Membership`).  It serves ONLY as the transition-agnostic
flexibility-diagram limit functor (a valid coefficient for cofiltered-limit
exactness), not as a deflation. -/
-- blueprint.tex cf:tate-les-lc (degree-`0` residual transition coefficient N_{U/V}; NOT
-- deflation(ii))
-- blueprint.tex foundations:tate-def
@[implicit_reducible]
noncomputable def restrictedTateZeroDeflation :
    tateCohomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) 0 ⟶
      tateCohomology (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) 0 :=
  (CFT.ProfiniteCohomology.tateCohomologyZeroIso
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom
    ≫ restrictedTateZeroSubTransition h SV SU hV hU hcompat
    ≫ (CFT.ProfiniteCohomology.tateCohomologyZeroIso
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv

omit [TotallyDisconnectedSpace G] in
/-- Transporting `restrictedTateZeroDeflation` through `tateCohomologyZeroIso`
recovers the module-quotient degree-`0` transition `restrictedTateZeroSubTransition`.
Standalone mirror of `unResidualTateZeroDeflation_layerIso`. -/
-- blueprint.tex cf:tate-les-lc (cross-group naturality of δ⁻¹ boundary at Θ⁰)
theorem restrictedTateZeroDeflation_layerIso :
    (CFT.ProfiniteCohomology.tateCohomologyZeroIso
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv
        ≫ restrictedTateZeroDeflation h SV SU hV hU hcompat
        ≫ (CFT.ProfiniteCohomology.tateCohomologyZeroIso
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
      = restrictedTateZeroSubTransition h SV SU hV hU hcompat := by
  simp only [restrictedTateZeroDeflation, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`0` target bridge: `restrictedTateZeroDeflation` is induced on the
invariants by `restrictedInvariantsTransition`.**  The canonical surjections
`tateZeroπ : (subrep S·)^{G/·} ↠ Ĥ⁰(subrep S·)` intertwine
`restrictedTateZeroDeflation` with `restrictedInvariantsTransition`.  Standalone
mirror of `tateZeroπ_comp_unResidualTateZeroDeflation`. -/
-- blueprint.tex cf:tate-les-lc (cross-group naturality of δ⁻¹ boundary at Θ⁰)
-- blueprint.tex foundations:tate-def
theorem tateZeroπ_comp_restrictedTateZeroDeflation :
    CFT.ProfiniteCohomology.tateZeroπ (Rep.subrepresentation (Rep.quotientToInvariants A
        V.toSubgroup) SV hV)
        ≫ restrictedTateZeroDeflation h SV SU hV hU hcompat
      = ModuleCat.ofHom (restrictedInvariantsTransition h SV SU hV hU hcompat)
        ≫ CFT.ProfiniteCohomology.tateZeroπ
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) := by
  rw [restrictedTateZeroDeflation, ← Category.assoc]
  have hV' : CFT.ProfiniteCohomology.tateZeroπ
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
        ≫ (CFT.ProfiniteCohomology.tateCohomologyZeroIso
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom
      = ModuleCat.ofHom (Submodule.mkQ
          (CFT.ProfiniteCohomology.normSubmodule
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV))) :=
    CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyZeroIso_hom
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
  rw [hV']
  rw [CFT.ProfiniteCohomology.tateZeroπ, restrictedTateZeroSubTransition]
  have key : ModuleCat.ofHom (Submodule.mkQ
          (CFT.ProfiniteCohomology.normSubmodule
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (restrictedInvariantsTransition h SV SU hV hU hcompat)
            (restrictedNormSubmodule_le_comap h SV SU hV hU hcompat))
      = ModuleCat.ofHom (restrictedInvariantsTransition h SV SU hV hU hcompat)
        ≫ ModuleCat.ofHom (Submodule.mkQ
            (CFT.ProfiniteCohomology.normSubmodule
              (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU))) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  rw [← Category.assoc, key, Category.assoc]

end RestrictedTateZeroDeflation

section RestrictedTateZeroDeflationNaturality

/-!
### Naturality of `restrictedTateZeroDeflation` under an equivariant residual-layer iso

Degree-`0` analogue of `restrictedDeflationTransition_naturality`
(`RestrictedDeflationTransition.lean`): for `V ≤ U` open normal, two residual
submodule systems `(SV, SU)` of `Rep.quotientToInvariants A ·` and `(SV', SU')` of
`Rep.quotientToInvariants A' ·`, related by equivariant `G/V`- and `G/U`-rep isos `φV, φU` whose
underlying `k`-linear maps intertwine the two `restrictedNormTransition`s
(hypothesis `hφ`), the degree-`0` naturality square commutes.
-/

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A A' : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  {SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)} {SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup)}
  {SV' : Submodule k (Rep.quotientToInvariants A' V.toSubgroup)} {SU' : Submodule k
      (Rep.quotientToInvariants A' U.toSubgroup)}
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hV' : ∀ g, SV' ≤ SV'.comap ((Rep.quotientToInvariants A' V.toSubgroup).ρ g))
  (hU' : ∀ g, SU' ≤ SU'.comap ((Rep.quotientToInvariants A' U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)
  (hcompat' : SV'.map (layerNormTransition (A := A') h) ≤ SU')
  (φV : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV ≅
      Rep.subrepresentation (Rep.quotientToInvariants A' V.toSubgroup) SV' hV')
  (φU : Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU ≅
      Rep.subrepresentation (Rep.quotientToInvariants A' U.toSubgroup) SU' hU')
  (hφ : ∀ x, (φU.hom).hom (restrictedNormTransition h SV SU hV hU hcompat x)
      = restrictedNormTransition h SV' SU' hV' hU' hcompat' ((φV.hom).hom x))

omit [TotallyDisconnectedSpace G] in
include hφ in
/-- **Naturality of the degree-`0` restricted deflation under an equivariant iso**
(degree-`0` analogue of `restrictedDeflationTransition_naturality`): the square

  `Ĥ⁰(G/V, SV) --Ĥ⁰(φV)--> Ĥ⁰(G/V, SV')`
  `      |deflation                |deflation'`
  `Ĥ⁰(G/U, SU) --Ĥ⁰(φU)--> Ĥ⁰(G/U, SU')`

commutes.  The cleanest route reduces to `tateZeroπ`-surjectivity plus the
invariants-level intertwining, via `tateCohomologyZeroIso` naturality and
`tateZeroπ_comp_restrictedTateZeroDeflation`. -/
-- blueprint.tex cf:flexibility (naturality of degree-0 restrictedTateZeroDeflation under φ)
theorem restrictedTateZeroDeflation_naturality :
    (tateCohomologyFunctor 0).map φV.hom
        ≫ restrictedTateZeroDeflation h SV' SU' hV' hU' hcompat'
      = restrictedTateZeroDeflation h SV SU hV hU hcompat
          ≫ (tateCohomologyFunctor 0).map φU.hom := by
  -- Invariants-level intertwining: exactly `hφ` transported through the
  -- coefficient invariants maps of `φV`, `φU` and the `restrictedInvariantsTransition`s.
  have hinv : ModuleCat.ofHom (CFT.ProfiniteCohomology.coeffInvariantsMap φV.hom)
        ≫ ModuleCat.ofHom (restrictedInvariantsTransition h SV' SU' hV' hU' hcompat')
      = ModuleCat.ofHom (restrictedInvariantsTransition h SV SU hV hU hcompat)
        ≫ ModuleCat.ofHom (CFT.ProfiniteCohomology.coeffInvariantsMap φU.hom) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    simp only [LinearMap.comp_apply]
    rw [restrictedInvariantsTransition_coe, CFT.ProfiniteCohomology.coeffInvariantsMap_coe,
      CFT.ProfiniteCohomology.coeffInvariantsMap_coe, restrictedInvariantsTransition_coe]
    exact (hφ w.1).symm
  -- Cancel the epimorphism `tateZeroπ` of the shared source, then reduce both
  -- sides to `hinv` via `tateZeroπ_comp_tateCohomologyFunctor_map` and
  -- `tateZeroπ_comp_restrictedTateZeroDeflation`.
  have : Epi (CFT.ProfiniteCohomology.tateZeroπ
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) :=
    (ModuleCat.epi_iff_surjective _).2 (CFT.ProfiniteCohomology.tateZeroπ_surjective _)
  rw [← cancel_epi (CFT.ProfiniteCohomology.tateZeroπ
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV))]
  conv_lhs => rw [← Category.assoc,
    CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyFunctor_map,
    Category.assoc, tateZeroπ_comp_restrictedTateZeroDeflation, ← Category.assoc]
  conv_rhs => rw [← Category.assoc, tateZeroπ_comp_restrictedTateZeroDeflation,
    Category.assoc, CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyFunctor_map,
    ← Category.assoc]
  rw [hinv]

end RestrictedTateZeroDeflationNaturality

end CFT.ClassFormations
