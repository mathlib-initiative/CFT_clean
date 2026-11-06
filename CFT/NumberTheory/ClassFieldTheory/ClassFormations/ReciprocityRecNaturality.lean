/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityDomainBridge

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIso

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NaturalityGroupIsoReciprocity


/-!
# Part 9: change-of-group naturality of `rec` under the layer group iso `e`

Deliverable of `class-formations-9-1-4`.  This module provides the
change-of-group naturality lemma for the finite reciprocity map
`ClassFieldTheory.finiteRec` needed to finish the assembly of
`recLayer_compatible` in `CFT/ClassFormations/Reciprocity.lean`
(parent `class-formations-9-1`).

Setting: `U K : OpenNormalSubgroup G` with `π : U ⟶ K` (so `U ≤ K`),
`Γ := G ⧸ U`, `Δ := reciprocityDelta U K = K/U ≤ Γ`, `B := Rep.quotientToInvariants A U`,
`e := reciprocityQuotientEquiv U K π : Γ ⧸ Δ ≃* G ⧸ K`,
`B^Δ := B.quotientToInvariants Δ`, `C^K := Rep.quotientToInvariants A K`.  Compact / totally
disconnected `G`.

## Main results

* `recDomainTransport_apply_compatiblePair` — the **bridge lemma**: the
  compatible-pair cohomology transport
  `(groupCohomologyIsoOfCompatiblePair e (layerQuotientInvariantsIso …).symm 0).hom`
  agrees pointwise with the layer-rep domain transport
  `(recDomainTransport A h).hom`; both are the identity on the underlying
  `A`-vectors.
* `rec_naturality_square` — the generic compatible-pair morphism-level square,
  pasted from `recProjection_naturality` (`class-formations-9-1-4-1`) and
  `reciprocityIso_naturality_groupIso` (`class-formations-9-1-4-2`).
* `rec_layer_naturality` — the naturality square specialised to the layers: for
  `w : H⁰(Γ/Δ, B^Δ)`,
  `Group.Abelianization.map e (rec (B^Δ) c' … w) = rec (C^K) c_K … (recDomainTransport … w)`,
  linking the inflated finite reciprocity map `rec (B^Δ) c'` to the profinite
  layer map `rec (C^K) c_K`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology
open TateCohomology (IsClassModule IsFundamentalClass tateClassOfCocycle)
open ClassFieldTheory

namespace ClassFieldTheory

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): uniform Fintype.ofFinite
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteReciprocityRecNaturality
    (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A : Rep ℤ G}

-- BUMP: A.1 (`respectTransparency.types`): `reciprocityDelta U K ≡ Subgroup.map (mk' U) K` seam.
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Bridge lemma.**  The degree-`0` compatible-pair cohomology transport
`(groupCohomologyIsoOfCompatiblePair e (layerQuotientInvariantsIso … ).symm 0).hom`
(the domain transport `q` appearing in `recProjection_naturality`) coincides,
pointwise on `w : H⁰(Γ/Δ, B^Δ)`, with the layer-rep domain transport
`(recDomainTransport A h).hom` (`ReciprocityDomainBridge.lean`).  Both maps are
the identity on the underlying `A`-vectors, so the equality is a
`Subtype`/`H0Iso`-injectivity computation using `map_H0Iso_hom_f`. -/
-- blueprint.tex cf:rec (degree-0 domain transport = compatible-pair transport)
theorem recDomainTransport_apply_compatiblePair
    (U K : OpenNormalSubgroup G) (π : U ⟶ K)
    (w : groupCohomology.H0
      ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
        (reciprocityDelta U K))) :
    (TateCohomology.groupCohomologyIsoOfCompatiblePair (reciprocityQuotientEquiv U K π)
        (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K π)).symm 0).hom.hom w
      = (recDomainTransport A (reciprocity_le_toSubgroup U K π)).hom.hom w := by
  -- Proof: (1) `groupCohomologyIsoOfCompatiblePair_hom` rewrites the compatible-pair
  -- transport as the functoriality map `groupCohomology.map e.symm (compatResSymmHom
  -- e φ.symm) 0`; (2) reduce to underlying `A`-vectors via injectivity of
  -- `(H0Iso C^K).hom` and two `Subtype.ext` (H0 → invariants → module);
  -- (3) `map_H0Iso_hom_f_apply` (+ `shortComplexH0_f`) gives the LHS vector as
  -- `(compatResSymmHom e φ.symm)` applied to `w`'s vector, `compatResSymmHom` is the
  -- identity on `A` (`layerQuotientInvariantsIso` is), and `recDomainTransport_hom_coe`
  -- gives the RHS vector = `w`'s vector.  The `A`-vector comparison is done in term
  -- mode (`congrArg Subtype.val` + `Eq.trans`) rather than `rw`, whose motive
  -- precheck runs at `instances` transparency where the semireducible
  -- `reciprocityDelta` does not unfold against `Subgroup.map (mk' U) K`.
  classical
  rw [TateCohomology.groupCohomologyIsoOfCompatiblePair_hom]
  have hinj : Function.Injective
      (groupCohomology.H0Iso (Rep.quotientToInvariants A K.toSubgroup)).hom.hom :=
    (ModuleCat.mono_iff_injective
      (groupCohomology.H0Iso (Rep.quotientToInvariants A K.toSubgroup)).hom).1 inferInstance
  apply hinj
  have hf := groupCohomology.map_H0Iso_hom_f_apply
    (f := (reciprocityQuotientEquiv U K π).symm.toMonoidHom)
    (φ := TateCohomology.compatResSymmHom (reciprocityQuotientEquiv U K π)
      (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K π)).symm) w
  simp only [groupCohomology.shortComplexH0_f] at hf
  -- Reduce both sides to their underlying `A`-vectors and compare in term mode
  -- (avoiding `rw`, whose motive precheck runs at `instances` transparency where
  -- the semireducible `reciprocityDelta` does not unfold against `Subgroup.map`).
  apply Subtype.ext
  apply Subtype.ext
  refine (congrArg Subtype.val hf).trans ?_
  exact (recDomainTransport_hom_coe (A := A) (U := U.toSubgroup) (K := K.toSubgroup)
    (reciprocity_le_toSubgroup U K π) w).symm

/-- **The morphism-level naturality square for `rec` under a group iso** (generic
compatible-pair form).  For a group iso `e : G₁ ≃* G₂`, a compatible coefficient
iso `φ : C₁ ≅ Rep.res e C₂`, and the transported cocycle
`c₁ = (mapCocycles₂ e φ.inv).hom c₂`, the finite reciprocity maps `rec C₁ c₁` and
`rec C₂ c₂` are intertwined by `abMapModule e` on the codomain and the degree-`0`
compatible-pair cohomology transport on the domain.  Paste of
`recProjection_naturality` (`class-formations-9-1-4-1`) and
`reciprocityIso_naturality_groupIso` (`class-formations-9-1-4-2`). -/
-- blueprint.tex def:finrec-rec (change-of-group naturality of `rec`)
theorem rec_naturality_square {G₁ G₂ : Type} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂]
    (e : G₁ ≃* G₂) {C₂ : Rep ℤ G₂} {C₁ : Rep ℤ G₁}
    (φ : C₁ ≅ Rep.res e.toMonoidHom C₂)
    (c₂ : cocycles₂ C₂) (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hC₁ : IsClassModule C₁)
    (hγ₁ : IsFundamentalClass C₁
      (tateClassOfCocycle C₁ ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂))) :
    (ClassFieldTheory.finiteRec C₁
        ((groupCohomology.mapCocycles₂ e.toMonoidHom φ.inv).hom c₂) hC₁ hγ₁)
        ≫ abMapModule e
      = (TateCohomology.groupCohomologyIsoOfCompatiblePair e φ.symm 0).hom
          ≫ (ClassFieldTheory.finiteRec C₂ c₂ hC₂ hγ₂) := by
  have h2 := reciprocityIso_naturality_groupIso e φ c₂ hC₂ hγ₂ hC₁ hγ₁
  have h1 := recProjection_naturality e φ
  simp only [ClassFieldTheory.finiteRec]
  slice_lhs 2 3 => rw [h2]
  slice_lhs 1 2 => rw [h1]
  simp only [Category.assoc]

/-- `abMapModule e` is `Group.Abelianization.map e` on the `Additive` carriers (the API consumers
rewrite with instead of unfolding `abMapModule`). -/
private theorem abMapModule_toMul_apply {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (y : ↑(ModuleCat.of ℤ (Additive (Group.Abelianization G₁)))) :
    Additive.toMul ((abMapModule e).hom y)
      = Group.Abelianization.map e.toMonoidHom (Additive.toMul y) := by
  simp only [abMapModule, TateCohomology.abMap, TateCohomology.abMapLin, ModuleCat.hom_ofHom,
    AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Change-of-group naturality of `rec` under the layer group iso `e`**
(`class-formations-9-1-4`).  With `Γ = G ⧸ U`, `Δ = K/U`, `B = Rep.quotientToInvariants A U`,
`e = reciprocityQuotientEquiv U K π : Γ⧸Δ ≃* G⧸K`, the inflated finite reciprocity
map `rec (B^Δ) c'` (with `c' = reciprocityCocycleLayer fm U K π`) and the
profinite layer map `rec (C^K) c_K` (with `c_K = fundamentalCocycleLayer fm K`)
are intertwined by the abelianization relabel `Group.Abelianization.map e` on the
codomain and the layer-rep domain transport `recDomainTransport` on the domain.

Proof: apply the generic square `rec_naturality_square` at `e`, the layer-rep iso
`φ = layerQuotientInvariantsIso A h`, and `c₂ = fundamentalCocycleLayer fm K`;
evaluate at `w`, rewrite the degree-`0` cohomology transport to
`recDomainTransport` via `recDomainTransport_apply_compatiblePair`, and unfold the
codomain relabel `abMapModule e` to `Group.Abelianization.map e`.  Here `c' =
reciprocityCocycleLayer fm U K π` is definitionally the transported cocycle
`(mapCocycles₂ e φ.inv).hom c₂`. -/
-- blueprint.tex cf:rec / prop:finrec-inflation (change-of-group naturality of `rec`)
theorem rec_layer_naturality (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (π : U ⟶ K)
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)]
    [DecidableEq ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)]
    [Finite (G ⧸ K.toSubgroup)] [DecidableEq (G ⧸ K.toSubgroup)]
    (w : groupCohomology.H0
      ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
        (reciprocityDelta U K))) :
    Group.Abelianization.map (reciprocityQuotientEquiv U K π).toMonoidHom
        (Additive.toMul
          ((ClassFieldTheory.finiteRec
              ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
                (reciprocityDelta U K))
              (reciprocityCocycleLayer fm U K π)
              (reciprocityLayer_isClassModule fm U K π)
              (reciprocityLayer_isFundamental fm U K π)).hom w))
      = Additive.toMul
          ((ClassFieldTheory.finiteRec (Rep.quotientToInvariants A K.toSubgroup)
              (fundamentalCocycleLayer fm K.toOpenSubgroup)
              (fixedRep_isClassModule fm K.toOpenSubgroup)
              (fundamentalCocycleLayer_isFundamental fm K.toOpenSubgroup)).hom
            ((recDomainTransport A (reciprocity_le_toSubgroup U K π)).hom.hom w)) := by
  classical
  -- Specialise the generic square to `e`, the layer-rep iso `φ`, and `c_K`; the
  -- fundamental-class hypothesis is transported along `reciprocityCocycleLayer_eq`.
  have key := rec_naturality_square (reciprocityQuotientEquiv U K π)
    (C₁ := (Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants (reciprocityDelta U K))
    (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K π))
    (fundamentalCocycleLayer fm K.toOpenSubgroup)
    (fixedRep_isClassModule fm K.toOpenSubgroup)
    (fundamentalCocycleLayer_isFundamental fm K.toOpenSubgroup)
    (reciprocityLayer_isClassModule fm U K π)
    (reciprocityCocycleLayer_eq fm U K π ▸ reciprocityLayer_isFundamental fm U K π)
  -- `rec` at the layer cocycle `reciprocityCocycleLayer` is `rec` at its unfolding
  -- (`reciprocityCocycleLayer_eq`); the fundamental-class proofs are irrelevant.
  have hrec : ∀ (c₁ c₂ : cocycles₂ ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
        (reciprocityDelta U K))) (_ : c₁ = c₂) hγ₁ hγ₂,
      ClassFieldTheory.finiteRec _ c₁ (reciprocityLayer_isClassModule fm U K π) hγ₁
        = ClassFieldTheory.finiteRec _ c₂ (reciprocityLayer_isClassModule fm U K π) hγ₂ := by
    rintro c₁ _ rfl _ _; rfl
  rw [hrec _ _ (reciprocityCocycleLayer_eq fm U K π) _
      (reciprocityCocycleLayer_eq fm U K π ▸ reciprocityLayer_isFundamental fm U K π),
    ← recDomainTransport_apply_compatiblePair U K π w]
  -- Evaluate the square at `w`; `abMapModule e` is `Group.Abelianization.map e` on `Additive`.
  have hw := congrArg (fun f => ModuleCat.Hom.hom f w) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
  rw [← abMapModule_toMul_apply]
  exact congrArg Additive.toMul hw

end ClassFieldTheory
