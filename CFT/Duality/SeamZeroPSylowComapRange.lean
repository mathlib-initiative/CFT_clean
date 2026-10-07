/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.SeamZeroPSylowComapCtsMap
import CFT.Duality.TateProfiniteOnePadicPrimaryBridge
import CFT.Duality.SeamRangePrimary
import CFT.ProfiniteCohomology.TateSeamH1System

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

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section SeamZeroRange

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)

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
    · exact AddSubgroup.mem_comap.mp x.2
    · exact (seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x).symm
  · rintro ⟨s, hs, rfl⟩
    -- Pull `s` back through the `AddEquiv` `eTgtA`; the preimage lands in the comap.
    have hmem : eTgtA.symm s
        ∈ (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom := by
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      exact hs
    refine ⟨seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA
        ⟨eTgtA.symm s, hmem⟩, ⟨_, rfl⟩, ?_⟩
    have hc := seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA
      ⟨eTgtA.symm s, hmem⟩
    simp only [AddEquiv.apply_symm_apply] at hc
    exact hc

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

`⊇` (the topological content): given `y ∈ primaryComponent (layer) = pSylow (layer)`,
apply the compact `p`-Sylow lift `exists_mem_pSylow_map_eq`
(`CFT/ClassFormations/CompactPSylowLift.lean`) to the continuous additive map
`f = π₃ ∘ eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0) → layer` (compact
Hausdorff source; continuous into the finite discrete layer since, via the
cone-leg law `hTgtπA`, `f = limit.π F U₀ ∘ Additive.toMul`).  It yields a
`p`-Sylow preimage `m₁`; then `y = f m₁ = π₃ (eTgtA m₁)` with `eTgtA m₁` in the
`p`-Sylow of `Ĥ⁰(G, S.X₃)` by `comap_abelianProfinitePSylow_addEquiv`.  `y` is in
`range f` because `π₃` is surjective (`tateProfiniteπ_zero_surjective`) and
`eTgtA` is an `AddEquiv`.  No `p^∞ ∣ #G` hypothesis is needed. -/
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
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) p
          : Set _) := by
  haveI hfin : Finite ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := finite_tateProfiniteLayer S.X₃ U₀ 0
  ext y
  constructor
  · -- `⊆`: `π₃` sends the source `p`-Sylow into `pSylow(layer) = primaryComponent`.
    rintro ⟨s, hs, rfl⟩
    exact SetLike.mem_coe.mpr
      ((abelianProfinitePSylow_eq_primaryComponent hp
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))).le
        (map_mem_abelianProfinitePSylow _ p hs))
  · -- `⊇`: the compact `p`-Sylow lift through the surjective continuous `π₃ ∘ eTgtA`.
    intro hy
    -- Discrete topology on the finite fixed layer (profinite as a finite space).
    letI tL : TopologicalSpace ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := ⊥
    haveI : DiscreteTopology ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := ⟨rfl⟩
    haveI : T2Space ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := inferInstance
    haveI : CompactSpace ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := Finite.compactSpace
    haveI : TotallyDisconnectedSpace ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := inferInstance
    haveI : IsTopologicalAddGroup ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
      { continuous_add := continuous_of_discreteTopology
        continuous_neg := continuous_of_discreteTopology }
    -- The continuous additive map `f = π₃ ∘ eTgtA` from the compact `ProfiniteGrp`
    -- incarnation onto the finite discrete layer.
    set f : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) →+
        ((_root_.tateCohomologyFunctor (0 : ℤ)).obj (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
      (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom.comp
        eTgtA.toAddMonoidHom with hfdef
    -- Continuity of `f`: via `hTgtπA`, `f = limit.π F U₀ ∘ Additive.toMul` into the
    -- finite (discrete) layer; `limit.π F U₀` is a `ProfiniteGrp` morphism (continuous).
    set F := tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp
      with hF
    haveI hfinF : Finite ↥(F.obj U₀) :=
      (finite_tateProfiniteLayer S.X₃ U₀ 0 :
        Finite ↥((tateProfiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))).obj U₀))
    haveI hdiscF : DiscreteTopology ↥(F.obj U₀) := Finite.instDiscreteTopology
    have hcont : Continuous (⇑(limit.π F U₀)) := (ProfiniteGrp.Hom.hom (limit.π F U₀)).continuous
    have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U₀)) (⇑(limit.π F U₀)) := by
      rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U₀))]; exact hcont
    have hfcont : Continuous ⇑f := by
      have hfun : (⇑f) = (fun a => limit.π F U₀ (Additive.toMul a)) := by
        funext a
        exact hTgtπA U₀ (Additive.toMul a)
      rw [hfun]
      exact hcont'.comp continuous_toMul
    -- `y` lies in `pSylow(layer)` (= `primaryComponent` on the finite layer) …
    have hyS : y ∈ abelianProfinitePSylow p ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
      (abelianProfinitePSylow_eq_primaryComponent hp
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))).ge
        (SetLike.mem_coe.mp hy)
    -- … and in `range f` (`π₃` surjective, `eTgtA` an `AddEquiv`).
    have hyR : y ∈ Set.range ⇑f := by
      obtain ⟨s, hs⟩ := tateProfiniteπ_zero_surjective S.X₃ U₀ y
      refine ⟨eTgtA.symm s, ?_⟩
      rw [hfdef]
      change (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
          (eTgtA (eTgtA.symm s)) = y
      rw [eTgtA.apply_symm_apply]
      exact hs
    -- The compact `p`-Sylow lift produces a `p`-Sylow preimage `m₁`.
    obtain ⟨m₁, hm₁mem, hm₁eq⟩ := exists_mem_pSylow_map_eq f hfcont hp hyS hyR
    refine ⟨eTgtA m₁, ?_, ?_⟩
    · -- `eTgtA m₁ ∈ pSylow(Ĥ⁰(G, S.X₃))`, via `comap_abelianProfinitePSylow_addEquiv`.
      have hcomap := comap_abelianProfinitePSylow_addEquiv eTgtA p
      rw [← hcomap] at hm₁mem
      exact AddSubgroup.mem_comap.mp hm₁mem
    · -- `π₃ (eTgtA m₁) = f m₁ = y`.
      exact hm₁eq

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
  -- (`tateProfiniteSeamZeroDeltaHom = tateProfiniteπ ≫ tateProfiniteδPSeamFixedLayer
  -- = tateProfiniteδSeam` definitionally) on the same `p`-Sylow comap domain, so
  -- they are equal as functions and have equal range.  The deliverable then reduces
  -- to the already-established sibling identity `seamPSylowComapCtsMap_range_eq`
  -- (`dual-5-3-1-1-2-2-2-1-2`), whose RHS is identical to ours.
  have hfun : ∀ x, seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x
      = seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x := by
    intro x
    apply Subtype.ext
    -- Coerce both values into `TateDisc S.X₁ 1` and match through the two `coe`
    -- lemmas; both equal `tateProfiniteδSeam.hom (eTgtA x)`.
    rw [seamPSylowComapCtsMap_apply_coe]
    have hprimal := seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x
    -- `seamZeroPSylowComapCtsMap` is defined with underlying hom `seamZeroPSylowComapHom`,
    -- so its coercion agrees with `seamZeroPSylowComapHom_coe`.
    rw [show ((seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x :
          ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)) : TateDisc S.X₁ 1)
        = ((seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x :
          ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)) : TateDisc S.X₁ 1) from rfl,
      hprimal]
    -- `tateProfiniteδSeam = tateProfiniteπ ≫ tateProfiniteδPSeamFixedLayer` definitionally.
    rfl
  rw [show Set.range ⇑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA)
      = Set.range ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA) from by
    ext y; simp only [Set.mem_range]; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, (hfun x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, hfun x⟩]
  exact seamPSylowComapCtsMap_range_eq S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA

end SeamZeroRange

end CFT.Duality
