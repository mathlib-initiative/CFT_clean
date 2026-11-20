/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamZeroPSylowComapCtsMap

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateProfiniteOnePadicPrimaryBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamRangePrimary

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamH1System


/-!
# Primal seam range identification for the `Ĥ¹(R)(p)` node (`dual-5-2-2-5-2-2-1-1`)

Supplies the source-side half of the primal seam exactness at `Ĥ¹(R)(p)`
(`exact_seamZeroPSylowComapCtsMap_at_R`, `dual-5-2-2-5-2-2-1`): the image of the
primal mixed profinite/discrete seam map `seamZeroPSylowComapCtsMap`
(`CFT/Duality/SeamZeroPSylowComapCtsMap.lean`) equals the image of the packaged
`p`-only padic seam boundary `tateProfiniteδPSeam`
(`CFT/ProfiniteCohomology/TateConnecting.lean`), transported through the
degree-`1` `p`-adic ↔ `primaryComponent` bridge
`e₁ := tateProfinitePadicOnePrimary_addEquiv S.X₁ p`
(`CFT/Duality/TateProfiniteOnePadicPrimaryBridge.lean`).

## Main declarations

* `seamZeroPSylowComapCtsMap_val_range` (PROVED) — the **primal-side
  localization**: coerced into `TateDisc S.X₁ 1`, the range of the primal seam
  map equals the fixed-layer boundary `tateProfiniteδPSeamFixedLayer` applied to
  the layer projection `π₃` of the `p`-Sylow of `Ĥ⁰(G, S.X₃)`.  This is the
  concrete "both images localize to the fixed finite layer" statement for the
  primal side (source of the deliverable's finite-layer route).
* `seamZeroPSylowComapCtsMap_range_eq` (deliverable, **proof deferred**) — the
  headline equality
  `Set.range ⇑seamZeroPSylowComapCtsMap = e₁ '' (Set.range ⇑tateProfiniteδPSeam.hom)`.

## Route (recorded for the deferred proof; hp-free)

`seamZeroPSylowComapCtsMap_val_range` localizes the primal side to
`tateProfiniteδPSeamFixedLayer '' (π₃ '' (abelianProfinitePSylow p Ĥ⁰(S.X₃)))`.
On the padic side, `tateProfiniteδPSeam` factors (via
`tateProfiniteδPSeam_factorsThroughFixedLayer`) as `(⊗ℤ_p)(π₃) ≫
(⊗ℤ_p)(tateProfiniteδPSeamFixedLayer)`, and `(⊗ℤ_p)(π₃)` is surjective
(`tateProfiniteπP_seam_source_surjective`), so
`range(tateProfiniteδPSeam.hom) = range((⊗ℤ_p)(tateProfiniteδPSeamFixedLayer).hom)`
(this is STEP A of `tateProfiniteδPSeam_range_eq_seamColim`).  Under the carrier
identification `e₁.symm z = (1 : ℤ_[p]) ⊗ₜ (z : TateDisc S.X₁ 1)`
(`tateProfinitePadicOneCarrierEquiv_symm_tmul` + torsion bridge), matching the two
localized images amounts to the equality of argument sets in the finite layer
`Ĥ⁰(G/U₀, S.X₃^{U₀})`:

  `π₃ '' (abelianProfinitePSylow p Ĥ⁰(S.X₃)) = AddCommGroup.primaryComponent (layer) p`,

whose nontrivial `⊇` direction is the **compact `p`-Sylow lift** through the
surjective continuous projection `π₃` (`exists_mem_pSylow_map_eq`,
`CFT/ClassFormations/CompactPSylowLift.lean`): every `p`-primary element of the
finite layer lifts to the `p`-Sylow of the compact source.  No `p^∞ ∣ #G`
hypothesis is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section SeamZeroRange

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂] in
/-- **Primal-side localization of the seam range.** Coerced into `TateDisc S.X₁ 1`,
the range of the primal seam map `seamZeroPSylowComapCtsMap` equals the fixed-layer
boundary `tateProfiniteδPSeamFixedLayer` applied to the finite-layer projection
`π₃ = tateProfiniteπ S.X₃ 0 le_rfl U₀` of the `p`-Sylow `abelianProfinitePSylow p
Ĥ⁰(G, S.X₃)`.

Proof: `seamZeroPSylowComapHom_coe` gives, on the comap subtype, the coercion of
each seam value as `δPSeamFixedLayer (π₃ (eTgtA x))`; the underlying `eTgtA` is an
`AddEquiv`, so as `x` ranges over `(abelianProfinitePSylow p Ĥ⁰(S.X₃)).comap eTgtA`
the projected argument `eTgtA x` ranges over exactly `abelianProfinitePSylow p
Ĥ⁰(S.X₃)`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (primal seam range localizes to fixed layer)
theorem seamZeroPSylowComapCtsMap_val_range (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (Subtype.val : ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) → TateDisc S.X₁ 1)
        '' (Set.range ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA))
      = (fun s : ↥(tateProfinite S.X₃ 0) =>
            ((tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom
              ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom s)
                : TateDisc S.X₁ 1))
          '' (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0) : Set _) := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    refine ⟨eTgtA (x : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
      ?_, ?_⟩
    · exact AddSubgroup.mem_comap.mp x.property
    · rw [seamZeroPSylowComapCtsMap_apply]
      exact (seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x).symm
  · rintro ⟨s, hs, rfl⟩
    -- Pull `s` back through the `AddEquiv` `eTgtA`; the preimage lands in the comap.
    have hmem : eTgtA.symm s
        ∈ (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom := by
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      exact hs
    refine ⟨seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA
        ⟨eTgtA.symm s, hmem⟩, ⟨_, rfl⟩, ?_⟩
    rw [seamZeroPSylowComapCtsMap_apply, seamZeroPSylowComapHom_coe]
    simp only [AddEquiv.apply_symm_apply]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂] in
/-- **Compact `p`-Sylow projects onto the fixed-layer `primaryComponent`**
(`dual-5-2-2-5-2-2-1-1-1`, blueprint `cf:tate-les-lc`(iii) compact `p`-Sylow lift
+ `profinite-cohom:tate-les` fixed-layer localization).  The finite-layer
projection `π₃ = tateProfiniteπ S.X₃ 0 le_rfl U₀` carries the profinite `p`-Sylow
of `Ĥ⁰(G, S.X₃)` onto the `p`-primary component of the fixed finite layer
`Ĥ⁰(G/U₀, S.X₃^{U₀})`.  This is the reusable topological crux that matches the
primal- and padic-side argument sets in the fixed layer (consumed by
`seamZeroPSylowComapCtsMap_range_eq`).

`⊆`: `map_mem_abelianProfinitePSylow` sends the source `p`-Sylow into the layer
`p`-Sylow, which equals `primaryComponent` because the layer is finite
(`abelianProfinitePSylow_eq_primaryComponent`, `finite_tateProfiniteLayer`).

`⊇` (the topological content): the compact `p`-Sylow lift through the surjective
continuous projection `π₃` (`exists_mem_pSylow_map_eq`,
`CFT/ClassFormations/CompactPSylowLift.lean`), already packaged as
`tateProfiniteπ_zero_pSylow_lift` (`CFT/Duality/SeamRangePrimary.lean`).
No `p^∞ ∣ #G` hypothesis is needed. -/
-- blueprint.tex cf:tate-les-lc (iii) (compact p-Sylow lift ~7615–7642)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, fixed-layer localization)
theorem tateProfiniteπ_pSylow_image_eq_primaryComponent (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (fun s : ↥(tateProfinite S.X₃ 0) =>
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom s)
        '' (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0) : Set _)
      = (AddCommGroup.primaryComponent
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
            (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) p
          : Set _) := by
  -- `eTgtA`/`hTgtπA` are no longer needed (the lift is `tateProfiniteπ_zero_pSylow_lift`, which
  -- uses the canonical transport datum); the statement keeps them (rule 5: binder names are
  -- statement text, so the unused hypothesis is silenced by a use, not renamed `_hTgtπA`).
  have _ := hTgtπA
  have hfin : Finite ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := finite_tateProfiniteLayer S.X₃ U₀ 0
  ext y
  constructor
  · -- `⊆`: `π₃` sends the source `p`-Sylow into `pSylow(layer) = primaryComponent`.
    rintro ⟨s, hs, rfl⟩
    exact SetLike.mem_coe.mpr
      ((abelianProfinitePSylow_eq_primaryComponent hp
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
            (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))).le
        (map_mem_abelianProfinitePSylow _ p hs))
  · -- `⊇`: the compact `p`-Sylow lift through the surjective `π₃`, extracted upstream as
    -- `tateProfiniteπ_zero_pSylow_lift` (`SeamRangePrimary.lean`).
    intro hy
    obtain ⟨w, hw, hwy⟩ :=
      tateProfiniteπ_zero_pSylow_lift (S := S) (U₀ := U₀) (p := p) hp ⟨y, hy⟩
    exact ⟨w, hw, by simpa only [LinearMap.toAddMonoidHom_coe] using hwy⟩

omit [TotallyDisconnectedSpace G] in
/-- **Primal seam range identification** (`dual-5-2-2-5-2-2-1-1`, blueprint
`dual:abstract`(ii) Step 3, source image half): the image of the primal mixed
profinite/discrete seam map equals the image of the packaged `p`-only padic seam
boundary `tateProfiniteδPSeam`, transported through the degree-`1` bridge
`e₁ := tateProfinitePadicOnePrimary_addEquiv S.X₁ p`.

Both images localize to the fixed finite layer `Ĥ⁰(G/U₀, S.X₃^{U₀})` via the
surjective limit projection `π₃`; the primal-side localization is
`seamZeroPSylowComapCtsMap_val_range` (proved above), the padic-side localization
is STEP A of `tateProfiniteδPSeam_range_eq_seamColim`, and the two match through
`e₁` once the finite-layer argument sets coincide (the compact `p`-Sylow lift,
`exists_mem_pSylow_map_eq`).  `hp`-free. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary seam Ĥ⁰(G,A'')(p) → H¹(G,A')(p), i = 0)
-- blueprint.tex dual:abstract (ii) Step 3 (primal seam exactness at Ĥ¹(R)(p), source image half)
theorem seamZeroPSylowComapCtsMap_range_eq [Fact p.Prime] (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Set.range ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA)
      = (tateProfinitePadicOnePrimary_addEquiv S.X₁ p)
          '' (Set.range ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom) := by
  -- The primal seam map `seamZeroPSylowComapCtsMap` and the pre-dual sibling
  -- `seamPSylowComapCtsMap` have the **same** underlying integral boundary
  -- (`tateProfiniteδSeam = tateProfiniteπ ≫ tateProfiniteδPSeamFixedLayer`, by unfolding both
  -- definitions through their equation lemmas) on the same `p`-Sylow comap domain, so they are
  -- equal as functions and have equal range.  The deliverable then reduces to the
  -- already-established sibling identity `seamPSylowComapCtsMap_range_eq`
  -- (`dual-5-3-1-1-2-2-2-1-2`), whose RHS is identical to ours.
  have hδ : tateProfiniteδSeam S hS U₀ h₁ h₂ h₃
      = tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀
        ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ := by
    rw [tateProfiniteδSeam, tateProfiniteδPSeamFixedLayer]
  have hfun : ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA)
      = ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA) := by
    funext x
    apply Subtype.ext
    rw [seamPSylowComapCtsMap_apply_coe, seamZeroPSylowComapCtsMap_apply,
      seamZeroPSylowComapHom_coe, hδ, ModuleCat.hom_comp, LinearMap.comp_apply]
    simp only [LinearMap.toAddMonoidHom_coe]
  rw [hfun]
  exact seamPSylowComapCtsMap_range_eq S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA

end SeamZeroRange

end TateCohomology
