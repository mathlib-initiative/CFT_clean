/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.GeneralDegreePresentation

/-!
# General-degree (`i ≤ -2`) inclusion naturality square — range consequence

This module records the **range-level consequence** of the general-degree
inclusion naturality square (`\label{cf:flexibility}`, blueprint.tex ~7360–7378,
degrees `i ≤ -2`).

The naturality square itself is supplied by
`tateNegLayerPresentation_inclusion_conj`
(`CFT/ClassFormations/GeneralDegreePresentation.lean`,
`class-formations-5-2-1-1-1-2-1-1`): under the presentation isos for
`F.residualRep U` and `Rep.quotientToInvariants A U.toSubgroup`, the categorical layer map
`(tateCohomologyFunctor i).map (F.inclusion U)` corresponds to the homology
functoriality `groupHomology.map (𝟙 (G ⧸ U)) (F.inclusion U) n` induced by the
subrepresentation inclusion `A(U) = F.residualRep U ⊆ Rep.quotientToInvariants A U.toSubgroup`.

Here we turn that square into the statement the layer-level norm-image bridge
consumer (`iInf_transition_range_le_inclusion`,
`class-formations-5-2-1-1-1-2`) actually needs:

  the range of the categorical inclusion map is exactly the image, under the
  presentation iso `(tateNegLayerPresentation U i n hmn).inv`, of the range of the
  homology inclusion map.

Equivalently: the range of the map induced (on the presentation carrier) by the
subrepresentation inclusion `A(U) ⊆ A^U` transports, under the presentation iso,
onto `range ((tateCohomologyFunctor i).map (F.inclusion U)).hom`.  Combined with
the transition-side identification
(`class-formations-5-2-1-1-1-2-1-2`) that transports
`⨅_V range (tateProfiniteTransition …)` onto the image of
`layerUniversalNorms A U = ⨅_V range (layerNormTransition …)`, this is what places
`⨅_V range (tateProfiniteTransition …)` inside
`range ((tateCohomologyFunctor i).map (F.inclusion U)).hom`.

## Reuse

`tateNegLayerPresentation`, `tateNegLayerPresentation_inclusion_conj`
(`class-formations-5-2-1-1-1-2-1-1`), `tateNegIsoHomology`, `groupHomology.map`,
`F.inclusion` / `F.residualRep`.  No new Tate object is introduced.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

universe u

section Layer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

-- Declared upstream seam: the components of Mathlib's `TateCohomology.isoGroupHomology` land in
-- `(groupHomology.functor k _ n).obj X`, read as `groupHomology X n` only by unfolding
-- `groupHomology.functor` (dashboard/annotations.json).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Range form of the general-degree inclusion naturality square**
(`\label{cf:flexibility}`, general-degree inclusion naturality square, `i ≤ -2`).

Under the presentation iso `tateNegLayerPresentation U i n hmn`, the range of the
categorical layer map `(tateCohomologyFunctor i).map (F.inclusion U)` is the image,
under `(tateNegLayerPresentation U i n hmn).inv`, of the range of the homology
map `groupHomology.map (𝟙 (G ⧸ U)) (F.inclusion U) n` induced by the
subrepresentation inclusion `A(U) = F.residualRep U ⊆ Rep.quotientToInvariants A U.toSubgroup`.

This is the inclusion-side ingredient of the layer-level norm-image bridge: it
lets the consumer transport a containment stated on the homology carrier back to
`range ((tateCohomologyFunctor i).map (F.inclusion U)).hom`. -/
-- blueprint.tex cf:flexibility (general-degree inclusion naturality square, i ≤ -2)
theorem tateNegPresentation_inclusion_range (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    LinearMap.range ((tateCohomologyFunctor i).map (F.inclusion U)).hom
      = Submodule.map (tateNegLayerPresentation (A := A) U i n hmn).inv.hom
          (LinearMap.range
            ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (F.inclusion U) n :
                groupHomology (F.residualRep U) n ⟶
                  groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom) := by
  -- Abbreviations for the four LinearMaps of the square.
  set a := ((tateCohomologyFunctor i).map (F.inclusion U)).hom with ha
  set b := ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (F.inclusion U) n :
      groupHomology (F.residualRep U) n ⟶
        groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom with hb
  set pU := (tateNegLayerPresentation (A := A) U i n hmn).hom.hom with hpU
  set pInv := (tateNegLayerPresentation (A := A) U i n hmn).inv.hom with hpInv
  set pR := (tateNegIsoHomology (F.residualRep U) i n hmn).hom.hom with hpR
  set pRinv := (tateNegIsoHomology (F.residualRep U) i n hmn).inv.hom with hpRinv
  -- The naturality square as a `LinearMap` identity `pU ∘ a = b ∘ pR`.
  have hsq : pU ∘ₗ a = b ∘ₗ pR := by
    have := tateNegLayerPresentation_inclusion_conj (A := A) F U i n hmn
    have h2 := congrArg CategoryTheory.ConcreteCategory.hom this
    simpa [ha, hb, hpU, hpR, ModuleCat.hom_comp, tateNegLayerPresentation_hom] using h2
  -- `pInv ∘ pU = id` and `pR` is surjective (`pR ∘ pRinv = id`).
  have hpInvpU : pInv ∘ₗ pU = LinearMap.id := by
    have := (tateNegLayerPresentation (A := A) U i n hmn).hom_inv_id
    have h2 := congrArg CategoryTheory.ConcreteCategory.hom this
    simpa [hpU, hpInv, ModuleCat.hom_comp, ModuleCat.hom_id] using h2
  have hpRsurj : Function.Surjective pR := by
    have := (tateNegIsoHomology (F.residualRep U) i n hmn).inv_hom_id
    have h2 := congrArg CategoryTheory.ConcreteCategory.hom this
    have hid : pR ∘ₗ pRinv = LinearMap.id := by
      simpa [hpR, hpRinv, ModuleCat.hom_comp, ModuleCat.hom_id] using h2
    exact fun y => ⟨pRinv y, by
      have := LinearMap.congr_fun hid y; simpa using this⟩
  -- Rewrite `a = pInv ∘ b ∘ pR`.
  have ha' : a = pInv ∘ₗ (b ∘ₗ pR) := by
    have : pInv ∘ₗ (pU ∘ₗ a) = pInv ∘ₗ (b ∘ₗ pR) := by rw [hsq]
    calc a = LinearMap.id ∘ₗ a := by simp
      _ = (pInv ∘ₗ pU) ∘ₗ a := by rw [hpInvpU]
      _ = pInv ∘ₗ (pU ∘ₗ a) := by rw [LinearMap.comp_assoc]
      _ = pInv ∘ₗ (b ∘ₗ pR) := this
  -- Compute the range.
  rw [ha', LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr hpRsurj, Submodule.map_top]

-- Long proof (≈45 lines). Necessary? Mostly: it is the iso-transport bookkeeping of
-- `tateNegLayerPresentation` (two inverse identities, injectivity) plus a two-level `⨅`
-- membership chase; the mathematics is two lines. General lemma? The transport is an instance
-- of `Submodule.map_iInf` along `Iso.toLinearEquiv`; not attempted here (the composites go
-- through the `.types` seam below, and the chase is short). Strategy: direct, not circular.
-- Declared upstream seam: the components of Mathlib's `TateCohomology.isoGroupHomology` land in
-- `(groupHomology.functor k _ n).obj X`, read as `groupHomology X n` only by unfolding
-- `groupHomology.functor` (dashboard/annotations.json).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Covering consequence of the general-degree inclusion square** (reduction to
the honest homology carrier; `\label{cf:flexibility}`, general-degree inclusion
naturality square, `i ≤ -2`).

This packages the inclusion-side range form (`tateNegPresentation_inclusion_range`,
this file) together with the transition-side image transport
(`tateProfiniteTransition_range_map_presentation`,
`class-formations-5-2-1-1-1-2-1-2`) into the containment the layer-level
norm-image bridge consumer (`iInf_transition_range_le_inclusion`,
`class-formations-5-2-1-1-1-2`) needs, **reduced to the honest carrier**: group
homology.

Concretely, the categorical transition intersection
`⨅_V range (tateProfiniteTransition A hVU i hi)` lands in the range of the
categorical inclusion map `(tateCohomologyFunctor i).map (F.inclusion U)` *as soon
as* the analogous containment holds on the homology carrier: the intersection of
the ranges of the induced homology transition maps
`layerNormTransitionHomology hVU n` lies in the range of the homology inclusion
map `groupHomology.map (𝟙 (G ⧸ U)) (F.inclusion U) n` induced by the
subrepresentation inclusion `A(U) = F.residualRep U ⊆ Rep.quotientToInvariants A U.toSubgroup`.

This lemma discharges all the presentation-iso transport bookkeeping between the
profinite-Tate world and the homology carrier; the hypothesis `H` is exactly the
remaining mathematical core (universal norms lie in the image of the inclusion),
which is the assembly job of the consumer using the
`universalNorms`/`layerNormLimitToUniversal`/`universalNorms_limit_surjective`
machinery. -/
-- blueprint.tex cf:flexibility (general-degree inclusion naturality square, i ≤ -2)
theorem iInf_tateProfiniteTransition_range_le_inclusion [TotallyDisconnectedSpace G]
    (F : FlexibleFamily A)
    (U : OpenNormalSubgroup G) (i : ℤ) (hi : i ≤ 0) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (H :
      (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
          LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom)
        ≤ LinearMap.range
            ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (F.inclusion U) n :
                groupHomology (F.residualRep U) n ⟶
                  groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom) :
    (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range
          (CFT.ProfiniteCohomology.tateProfiniteTransition A hVU i hi).hom)
      ≤ LinearMap.range
          ((tateCohomologyFunctor i).map (F.inclusion U)).hom := by
  set pU := (tateNegLayerPresentation (A := A) U i n hmn).hom.hom with hpU
  set pInv := (tateNegLayerPresentation (A := A) U i n hmn).inv.hom with hpInv
  -- `pInv ∘ pU = id` and `pU ∘ pInv = id`.
  have hpInvpU : pInv ∘ₗ pU = LinearMap.id := by
    have := (tateNegLayerPresentation (A := A) U i n hmn).hom_inv_id
    have h2 := congrArg CategoryTheory.ConcreteCategory.hom this
    simpa [hpU, hpInv, ModuleCat.hom_comp, ModuleCat.hom_id] using h2
  have hpUpInv : pU ∘ₗ pInv = LinearMap.id := by
    have := (tateNegLayerPresentation (A := A) U i n hmn).inv_hom_id
    have h2 := congrArg CategoryTheory.ConcreteCategory.hom this
    simpa [hpU, hpInv, ModuleCat.hom_comp, ModuleCat.hom_id] using h2
  have hpUinj : Function.Injective pU :=
    Function.LeftInverse.injective (g := pInv) (LinearMap.congr_fun hpInvpU)
  -- `map pU (range inclusion) = range b`.
  have hmapincl :
      Submodule.map pU
          (LinearMap.range
            ((tateCohomologyFunctor i).map (F.inclusion U)).hom)
        = LinearMap.range
            ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (F.inclusion U) n :
                groupHomology (F.residualRep U) n ⟶
                  groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom := by
    have hincl := tateNegPresentation_inclusion_range (A := A) F U i n hmn
    rw [← hpInv] at hincl
    rw [hincl, ← Submodule.map_comp, hpUpInv, Submodule.map_id]
  -- Membership chase.
  intro x hx
  have hx' := fun V => Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp hx V)
  -- `pU x` lands in the homology-transition intersection.
  have hmid : pU x ∈
      (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (layerNormTransitionHomology (A := A) hVU n).hom) := by
    rw [Submodule.mem_iInf]; intro V; rw [Submodule.mem_iInf]; intro hVU
    have hrng := tateProfiniteTransition_range_map_presentation (A := A) hVU i hi n hmn
    rw [← hpU] at hrng
    rw [← hrng]
    exact Submodule.mem_map_of_mem (hx' V hVU)
  -- Apply `H`, then transport back through `pU`.
  have hin : pU x ∈ Submodule.map pU
      (LinearMap.range
        ((tateCohomologyFunctor i).map (F.inclusion U)).hom) := by
    rw [hmapincl]; exact H hmid
  obtain ⟨z, hz, hzeq⟩ := hin
  exact (hpUinj hzeq) ▸ hz

end Layer

end CFT.ClassFormations
