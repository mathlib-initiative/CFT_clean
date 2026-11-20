/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContCochainLayerColim


/-!
# Part 7 (P4a prerequisite): domain colimit of the U-side continuous-cochain system

This module gives the **domain (`U`-side) colimit description**, in `ModuleCat k`,
of the degree-`n` evaluation of the domain continuous finite-layer cochain system
`uSideContCochainSystem A H ⋙ eval n`.  The coefficient at layer `U` is `A^U`
(`uSideContRep`), **not** `(res A)^{H∩U}`; the identification of the colimit apex
routes the coefficient change `colim_U A^U ≅ colim_U (res A)^{H∩U} = res A` through
the coefficient continuous-cochain natural transformation
`coeffContCochainNatTrans A H : uSideContCochainSystem A H ⟶ hSideContCochainSystem A H`.

The key input is `colimMap_coeffContCochainNatTrans_whiskerEval_isIso`
(`prop:colim-finite`, routed through `coeffColimMap` / `coeffColimMap_isIso`):
after taking the degree-`n` filtered colimit over `U ⭍ G`, the coefficient change
map becomes an isomorphism.  Given the codomain colimit
`isColimit_hSideContCochainCodomainCocone` (apex `contCochainSubmodule (res A) n`),
transporting it back along the coefficient natTrans yields the domain colimit with
the *same* apex.

## Main results

* `ContinuousCohomology.isColimitPrecomposeOfColimMapIso` — a general transport:
  a colimit cocone `c` on `G` pulls back, along a natTrans `α : F ⟶ G` whose
  colimit map `colimMap α` is an iso, to a colimit cocone on `F`
  (`(Cocone.precompose α).obj c`).
* `ContinuousCohomology.isColimit_uSideContCochainDomainCocone` — the domain
  `IsColimit` cocone for `uSideContCochainSystem A H ⋙ eval n` with apex
  `contCochainSubmodule (Rep.res H.subtype A) n`, for `IsDiscrete A` and closed `H`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section GeneralTransport

variable {J C : Type*} [Category J] [Category C] {F G : J ⥤ C}
  [HasColimitsOfShape J C]

/-- **Colimit transport across a natTrans with an iso colimit map.**  If
`α : F ⟶ G` is a natural transformation whose filtered colimit map `colimMap α`
is an isomorphism, then any colimit cocone `c` on `G` pulls back to a colimit
cocone `(Cocone.precompose α).obj c` on `F` (with the same apex `c.pt`).

The comparison `colimit.desc F ((Cocone.precompose α).obj c)` factors as
`colimMap α ≫ colimit.desc G c`, a composite of isos, so it is an iso and the
pulled-back cocone is a colimit. -/
noncomputable def isColimitPrecomposeOfColimMapIso (α : F ⟶ G) [IsIso (colimMap α)]
    {c : Cocone G} (hc : IsColimit c) :
    IsColimit ((Cocone.precompose α).obj c) := by
  haveI hd : IsIso (colimit.desc G c) :=
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit G) hc).isIso_hom
  let e : colimit F ≅ c.pt := asIso (colimMap α) ≪≫ asIso (colimit.desc G c)
  refine (colimit.isColimit F).ofIsoColimit (Cocone.ext e ?_)
  intro j
  have he : e.hom = colimit.desc F ((Cocone.precompose α).obj c) := colimit.map_desc c α
  rw [he]
  exact colimit.ι_desc _ j

end GeneralTransport

section USideDomain

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (A : Rep.{u, u, u} k G) (H : Subgroup G)

/-- The degree-`n` domain cocone for the `U`-side continuous-cochain system,
obtained by pulling back the codomain cocone `hSideContCochainCodomainCocone`
along the degree-`n` evaluation of the coefficient continuous-cochain natural
transformation `coeffContCochainNatTrans A H`.  Its apex is
`contCochainSubmodule (Rep.res H.subtype A) n`. -/
-- blueprint.tex triviality:sylow (2), profinite-cohom:colim (domain cocone)
@[implicit_reducible]
noncomputable def uSideContCochainDomainCocone (hHc : IsClosed (H : Set G)) (n : ℕ) :
    Cocone (uSideContCochainSystem A H ⋙
      HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
  (Cocone.precompose (Functor.whiskerRight (coeffContCochainNatTrans A H)
    (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n))).obj
    (hSideContCochainCodomainCocone A H hHc n)

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Injectivity of each `U`-side domain cocone leg** (`prop:colim-finite`,
leg-injectivity half of the filtered-colimit recognition).  The degree-`n` leg
`(uSideContCochainDomainCocone A H hHc n).ι.app U` is the composite of the
coefficient-inclusion cochain map `A^U ↪ (res A)^{H∩U}` (a degreewise injective
coefficient inclusion) with the injective continuous finite-layer inflation into
`C^n_cont(H, res A)`, hence injective.

Deferred to the child proof task: this is the non-circular replacement for the
`colimMap_coeffContCochainNatTrans_whiskerEval_isIso` leg data. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem uSideContCochainDomainCocone_leg_injective
    (hHc : IsClosed (H : Set G)) (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ) :
    Function.Injective ((CategoryTheory.forget (ModuleCat.{u} k)).map
      ((uSideContCochainDomainCocone A H hHc n).ι.app U)) := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- By the `Cocone.precompose`/`Cocone.whisker` definitions, the degree-`n`
  -- domain leg is the composite of three maps:
  --   (1) the coefficient-inclusion cochain map `A^U ↪ (res A)^{H∩U}`
  --       `(contCochainComplexPost (transportCoeff A H U.unop)).f n`,
  --   (2) the finite/continuous layer-cochain iso component at the reindexed
  --       layer `H∩U`, and
  --   (3) the continuous finite-layer inflation `(contCochainInflation _).f n`.
  -- All three are injective, so the composite is injective.
  set W := (restrictionIndexFunctor H).obj U with hW
  have hleg :
      (uSideContCochainDomainCocone A H hHc n).ι.app U
        = ((contCochainComplexPost (transportCoeff A H U.unop)).f n)
          ≫ (((contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app W).f n)
          ≫ (contCochainInflation (M := Rep.res H.subtype A) W.unop).f n := rfl
  rw [hleg]
  -- injectivity of each factor
  have hf1 : Function.Injective
      ((contCochainComplexPost (transportCoeff A H U.unop)).f n).hom := by
    intro x y hxy
    apply Subtype.ext
    funext g
    have hval : (((contCochainComplexPost (transportCoeff A H U.unop)).f n).hom x).val g
        = (((contCochainComplexPost (transportCoeff A H U.unop)).f n).hom y).val g := by
      rw [hxy]
    rw [contCochainComplexPost_f_hom_apply, contCochainComplexPost_f_hom_apply] at hval
    exact Submodule.inclusion_injective invariants_le_res hval
  have hf2 : Function.Injective
      (((contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app W).f n).hom := by
    have : IsIso (((contFiniteLayerCochainSystemIso (Rep.res H.subtype A)).hom.app W).f n) :=
      inferInstance
    rw [← ModuleCat.mono_iff_injective]
    infer_instance
  have hf3 : Function.Injective
      ((contCochainInflation (M := Rep.res H.subtype A) W.unop).f n).hom :=
    contCochainInflation_f_injective (Rep.res H.subtype A) W.unop n
  -- assemble: the forgetful image of the composite is the composite of functions
  exact (hf3.comp hf2).comp hf1

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
/-- **Codomain-leg joint surjectivity** (auxiliary input to the domain-leg joint
surjectivity).  Every element of the domain cocone apex
`contCochainSubmodule (Rep.res H.subtype A) n` is hit by some codomain leg
`(hSideContCochainCodomainCocone A H hHc n).ι.app U`.  This is exactly the
joint-surjectivity direction of the codomain filtered colimit
`isColimit_hSideContCochainCodomainCocone`; extracting it from that `IsColimit`
(filtered index, `forget` reflects filtered colimits) is deferred to the child
proof task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem uSideContCochainDomainCocone_codomainLegSurjective
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (x : (CategoryTheory.forget (ModuleCat.{u} k)).obj
      (uSideContCochainDomainCocone A H hHc n).pt) :
    ∃ (U : (OpenNormalSubgroup G)ᵒᵖ)
      (w : (CategoryTheory.forget (ModuleCat.{u} k)).obj
        ((hSideContCochainSystem A H ⋙
          HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).obj U)),
      x = (CategoryTheory.forget (ModuleCat.{u} k)).map
        ((hSideContCochainCodomainCocone A H hHc n).ι.app U) w := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- The domain-cocone apex is *definitionally* the codomain-cocone apex, so `x`
  -- lives in the forgetful image of the codomain apex.  The forgetful functor
  -- preserves this filtered colimit, so its image is a colimit cocone in `Type`;
  -- a colimit cocone has jointly surjective legs (`Types.jointly_surjective`).
  have hc := isColimit_hSideContCochainCodomainCocone A H hA hHc n
  have ht : IsColimit ((CategoryTheory.forget (ModuleCat.{u} k)).mapCocone
      (hSideContCochainCodomainCocone A H hHc n)) :=
    isColimitOfPreserves (CategoryTheory.forget (ModuleCat.{u} k)) hc
  obtain ⟨U, w, hw⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit ht x
  exact ⟨U, w, hw.symm⟩

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
/-- **Finite-family coefficient descent.**  Finitely many elements of `A`, each fixed by
`H ∩ U`, are simultaneously fixed by one deeper open normal `V ≤ U` when `A` is discrete:
the finite-family form of `exists_le_mem_invariants`, extracted from
`uSideContCochainDomainCocone_coeffDescent`. -/
theorem exists_le_forall_mem_invariants {ι : Type*} [Finite ι] (hA : IsDiscrete A)
    (U : OpenNormalSubgroup G) (u : ι → A.V)
    (hu : ∀ i, u i ∈ Representation.invariants ((Rep.res H.subtype A).ρ.comp
      ((U : Subgroup G).subgroupOf H).subtype)) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧
      ∀ i, u i ∈ Representation.invariants (A.ρ.comp (V : Subgroup G).subtype) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨U, le_rfl, isEmptyElim⟩
  have := Fintype.ofFinite ι
  choose Vof hVof using fun i => exists_le_mem_invariants (A := A) H hA U (u i) (hu i)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty Vof ⊓ U, inf_le_right, fun i => ?_⟩
  exact invariants_comp_subtype_mono
    (fun x hx => (le_trans inf_le_left (Finset.inf'_le _ (Finset.mem_univ i)) :
      Finset.univ.inf' Finset.univ_nonempty Vof ⊓ U ≤ Vof i) hx) (hVof i).2

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
/-- **Coefficient descent** (the discreteness heart of the domain-leg joint
surjectivity, `triviality:sylow` (2)).  A finite-layer continuous cochain `w`
over the layer `U` (values in `(Rep.res H.subtype A)^{H∩U}`) descends — after
passing to a deeper layer `V ≤ U` (`f : U ⟶ V`) — to an `A^V`-valued layer
cochain `z`: the coefficient-inclusion image of `z` under
`coeffContCochainNatTrans` equals the layer inflation of `w`.  This is where
discreteness of `A` enters: each of the finitely many `H∩U`-fixed values of `w`
lies in `A^V` for a common deeper open normal `V` (`exists_le_mem_invariants` /
`exists_openNormalSubgroup_mem_invariants`).  Deferred to the child proof task. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem uSideContCochainDomainCocone_coeffDescent
    (hA : IsDiscrete A) (n : ℕ) (U : (OpenNormalSubgroup G)ᵒᵖ)
    (w : (CategoryTheory.forget (ModuleCat.{u} k)).obj
      ((hSideContCochainSystem A H ⋙
        HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).obj U)) :
    ∃ (V : (OpenNormalSubgroup G)ᵒᵖ) (f : U ⟶ V)
      (z : (CategoryTheory.forget (ModuleCat.{u} k)).obj
        ((uSideContCochainSystem A H ⋙
          HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).obj V)),
      (CategoryTheory.forget (ModuleCat.{u} k)).map
          ((Functor.whiskerRight (coeffContCochainNatTrans A H)
            (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).app V) z
        = (CategoryTheory.forget (ModuleCat.{u} k)).map
          ((hSideContCochainSystem A H ⋙
            HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).map f) w := by
  classical
  have hUN : (U.unop : Subgroup G).Normal := U.unop.isNormal'
  have hUHN : ((U.unop : Subgroup G).subgroupOf H).Normal := U.unop.isNormal'.subgroupOf H
  -- The layer group at `U` is finite, so `w` has finitely many values, each fixed
  -- by `U ∩ H`; discreteness of `A` gives one deeper `V ≤ U` fixing all of them.
  obtain ⟨V, hV_le_U, hmemV⟩ := exists_le_forall_mem_invariants (A := A)
    (ι := Fin n → (↥H ⧸ (U.unop : Subgroup G).subgroupOf H)) H hA U.unop
    (fun σ => (w.val σ).val) (fun σ => (w.val σ).property)
  have hVU_sub : (V : Subgroup G) ≤ (U.unop : Subgroup G) := fun x hx => hV_le_U hx
  have hVN : (V : Subgroup G).Normal := V.isNormal'
  have hVHN : ((V : Subgroup G).subgroupOf H).Normal := V.isNormal'.subgroupOf H
  have : DiscreteTopology (↥H ⧸ (V : Subgroup G).subgroupOf H) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS H V).isOpen'
  -- The layer quotient projection `↥H ⧸ (V∩H) ↠ ↥H ⧸ (U∩H)`.
  set project : (↥H ⧸ (V : Subgroup G).subgroupOf H) →*
      (↥H ⧸ (U.unop : Subgroup G).subgroupOf H) :=
    QuotientGroup.map ((V : Subgroup G).subgroupOf H)
      ((U.unop : Subgroup G).subgroupOf H) (MonoidHom.id ↥H)
      (by simpa using Subgroup.subgroupOf_mono H hVU_sub) with hproj
  -- The `A^V`-valued layer cochain `z`.
  refine ⟨Opposite.op V, (homOfLE hVU_sub).op,
    ⟨fun g => ⟨(w.val (fun t => project (g t))).val, hmemV _⟩, ?_⟩, ?_⟩
  · -- continuity is automatic over the finite discrete layer group
    rw [contCochainSubmodule_eq_top]
    exact Submodule.mem_top
  · -- degreewise equality of the two `(res A)^{V∩H}`-valued cochains
    apply Subtype.ext
    funext g
    change (((contCochainComplexPost (transportCoeff A H (Opposite.op V).unop)).f n).hom _).val g
        = (((contLayerInflationMap (Rep.res H.subtype A)
            (Subgroup.subgroupOf_mono H hVU_sub)).f n).hom w).val g
    rw [contCochainComplexPost_f_hom_apply, contLayerInflationMap,
      contCochainsMap_f_hom_apply]
    apply Subtype.ext
    rfl

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
/-- **Joint surjectivity of the `U`-side domain cocone legs** (`prop:colim-finite`,
`triviality:sylow` (2)).  Machine-checked cocone-transport reduction: given `x`
in the apex, the codomain legs are jointly surjective
(`uSideContCochainDomainCocone_codomainLegSurjective`), so `x = codomainLeg_U w`;
the coefficient descent (`uSideContCochainDomainCocone_coeffDescent`) produces a
deeper `V ≤ U` and an `A^V`-valued layer cochain `z` whose coefficient-inclusion
image is the layer inflation of `w`.  The domain leg factors *definitionally* as
the coefficient inclusion `coeffContCochainNatTrans` followed by the codomain
leg, and the codomain cocone naturality (`Cocone.w`) identifies the inflation of
`w` with `w`, so `x = domainLeg_V z`. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
theorem uSideContCochainDomainCocone_leg_jointlySurjective
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ)
    (x : (CategoryTheory.forget (ModuleCat.{u} k)).obj
      (uSideContCochainDomainCocone A H hHc n).pt) :
    ∃ (U : (OpenNormalSubgroup G)ᵒᵖ)
      (y : (CategoryTheory.forget (ModuleCat.{u} k)).obj
        ((uSideContCochainSystem A H ⋙
          HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).obj U)),
      x = (CategoryTheory.forget (ModuleCat.{u} k)).map
        ((uSideContCochainDomainCocone A H hHc n).ι.app U) y := by
  obtain ⟨U, w, hw⟩ :=
    uSideContCochainDomainCocone_codomainLegSurjective A H hA hHc n x
  obtain ⟨V, f, z, hz⟩ :=
    uSideContCochainDomainCocone_coeffDescent A H hA n U w
  refine ⟨V, z, ?_⟩
  -- The domain cocone leg factors definitionally as `α.app V ≫ c.ι.app V`, where
  -- `α` is the coefficient-inclusion natTrans and `c` the codomain cocone.
  have hleg : (uSideContCochainDomainCocone A H hHc n).ι.app V
      = (Functor.whiskerRight (coeffContCochainNatTrans A H)
          (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)).app V
        ≫ (hSideContCochainCodomainCocone A H hHc n).ι.app V := rfl
  rw [hw, hleg, Functor.map_comp, ConcreteCategory.comp_apply, hz, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, (hSideContCochainCodomainCocone A H hHc n).w f]

/-- **Domain colimit description of the `U`-side continuous-cochain eval system**
(`triviality:sylow` (2), `prop:colim-finite`, `profinite-cohom:colim`).  For a
closed subgroup `H ⊆ G` of a profinite group and a discrete `G`-module `A`, the
degree-`n` cocone `uSideContCochainDomainCocone A H hHc n` — with apex
`contCochainSubmodule (Rep.res H.subtype A) n` (the coefficient at each layer `U`
is `A^U`, identified with `(res A)^{H∩U}` in the filtered colimit through
`coeffColimMap`) — is a colimit in `ModuleCat k`.

**Non-circular proof** (`triviality-2-3-2-2-4-2-2-2-1-1-4-1-2-1-1-3-1`): the index
category `(OpenNormalSubgroup G)ᵒᵖ` is filtered and the forgetful functor
`forget (ModuleCat k)` reflects filtered colimits, so by
`Types.FilteredColimit.isColimitOf'` it suffices that the legs are jointly
surjective (`uSideContCochainDomainCocone_leg_jointlySurjective`) and each leg is
injective (`uSideContCochainDomainCocone_leg_injective`) — the same recognition
used for the codomain colimit `isColimit_finiteLayerCochainCocone_eval`
(`ContinuousCochain.lean`).  This deliberately does **not** route through
`colimMap_coeffContCochainNatTrans_whiskerEval_isIso`, so the dependency edge to
the whiskerEval iso is reversed: that iso is now provable *from* this colimit. -/
-- blueprint.tex triviality:sylow (2), prop:colim-finite, profinite-cohom:colim
noncomputable def isColimit_uSideContCochainDomainCocone
    (hA : IsDiscrete A) (hHc : IsClosed (H : Set G)) (n : ℕ) :
    IsColimit (uSideContCochainDomainCocone A H hHc n) := by
  haveI : CategoryTheory.IsFiltered (OpenNormalSubgroup G)ᵒᵖ := inferInstance
  refine isColimitOfReflects (CategoryTheory.forget (ModuleCat.{u} k)) ?_
  refine Limits.Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · -- joint surjectivity of the legs
    intro x
    exact uSideContCochainDomainCocone_leg_jointlySurjective A H hA hHc n x
  · -- injectivity of each leg
    intro U x y hxy
    refine ⟨U, 𝟙 U, ?_⟩
    have hinj := uSideContCochainDomainCocone_leg_injective A H hHc n U hxy
    simp only [CategoryTheory.Functor.map_id]
    exact hinj

end USideDomain

end ContinuousCohomology
