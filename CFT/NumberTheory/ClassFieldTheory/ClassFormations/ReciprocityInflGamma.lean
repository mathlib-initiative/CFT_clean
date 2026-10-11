/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflationBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Part 9: the fundamental-class relation `eq:finrec-infl-gamma` for the layers

Deliverable 2 of the reciprocity-inflation bridge (parent `class-formations-9-1-2`),
building on the layer-rep iso `layerQuotientInvariantsIso`
(`class-formations-9-1-2-1`, `ReciprocityLayerTransport.lean`).

Setting: `U K : OpenNormalSubgroup G` with `π : U ⟶ K` (so `U ≤ K`).  Put
`Γ := G ⧸ U`, `B := Rep.quotientToInvariants A U : Rep ℤ Γ`,
`Δ := reciprocityDelta U K = K/U ≤ Γ` (normal), and
`e := reciprocityQuotientEquiv U K hUK : Γ ⧸ Δ ≃* G ⧸ K` (Noether's third-isomorphism iso).

## Deliverables

* `reciprocityCocycleLayer fm U K hUK : cocycles₂ (B.quotientToInvariants Δ)` — the
  transported `K`-cocycle `c'`, obtained from `fundamentalCocycleLayer fm K`
  (a `cocycles₂ (Rep.quotientToInvariants A K)` over `G ⧸ K`) by
  `groupCohomology.mapCocycles₂`
  along `e.toMonoidHom` and the rep-iso `(layerQuotientInvariantsIso …).inv`, so it
  lands on `B.quotientToInvariants Δ` over `Γ ⧸ Δ`.
* `reciprocityLayer_isClassModule` — `IsClassModule (B.quotientToInvariants Δ)`
  (transport of `fixedRep_isClassModule` for `K` across the layer-rep iso and `e`).
* `reciprocityLayer_isFundamental` — `IsFundamentalClass (B.quotientToInvariants Δ)
  (tateClassOfCocycle _ c')` (transport of `fundamentalCocycleLayer_isFundamental`
  for `K`).
* `reciprocityLayer_inflGammaRel` — the relation
  `ClassFieldTheory.InflGammaRel B Δ (fundamentalCocycleLayer fm U) c'`
  (`eq:finrec-infl-gamma`): `inf(γ_{Γ/Δ}) = (#Δ)·γ_Γ` in `Ĥ²(Γ, B)`, the finite
  `tateInf2`/`tateClassOfCocycle` form of the profinite inflation compatibility
  `inflationMap_fundamentalClassLayer` (`inf(γ_K) = [K:U]·γ_U`, `InvMap.lean`),
  matching `#Δ = Nat.card (K/U) = (U:Subgroup G).relIndex K = [K:U]`.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open TateCohomology (IsClassModule IsFundamentalClass tateClassOfCocycle)
open TateCohomology (tateCohomologyIsoGroupCohomology)

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A : Rep ℤ G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `U ≤ K` on the underlying subgroups, from the poset morphism `π : U ⟶ K`. -/
theorem reciprocity_le_toSubgroup (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    (U.toSubgroup) ≤ (K.toSubgroup) := by
  intro x hx
  exact (leOfHom hUK) hx

/-- **Transport of `IsClassModule` along a group isomorphism and a compatible
coefficient isomorphism.**  If `e : G₁ ≃* G₂` is a group isomorphism of finite
groups, `C₂ : Rep ℤ G₂` is a class module, and `φ : Rep.res e.toMonoidHom C₂ ≅ C₁`
is a compatible coefficient isomorphism, then `C₁ : Rep ℤ G₁` is a class module.

The two conditions of `IsClassModule` quantify over all subgroups; for each
`H₁ ≤ G₁` we transport conditions (i)/(ii) from `C₂` at the image subgroup
`H₂ = H₁.map e` along the Tate-cohomology group-isomorphism
`TateCohomology.tateCohomologyIsoOfCompatiblePair` for the restricted group iso
`e' := e.subgroupMap H₁ : H₁ ≃* H₂` and the restricted coefficient iso, using
`Nat.card H₁ = Nat.card H₂`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — class-module group-iso transport
theorem isClassModule_of_mulEquiv {G₁ G₂ : Type} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (e : G₁ ≃* G₂) {C₁ : Rep ℤ G₁} {C₂ : Rep ℤ G₂}
    (φ : Rep.res e.toMonoidHom C₂ ≅ C₁) (h : IsClassModule C₂) :
    IsClassModule C₁ := by
  rw [TateCohomology.isClassModule_iff] at h ⊢
  intro H₁
  let : Fintype ↥H₁ := Fintype.ofFinite _
  let : Fintype ↥(H₁.map (e : G₁ →* G₂)) := Fintype.ofFinite _
  let e' := e.subgroupMap H₁
  have hobj : Rep.res e'.toMonoidHom (Rep.res (H₁.map (e : G₁ →* G₂)).subtype C₂)
      = Rep.res H₁.subtype (Rep.res e.toMonoidHom C₂) := rfl
  let φ' : Rep.res e'.toMonoidHom (Rep.res (H₁.map (e : G₁ →* G₂)).subtype C₂)
      ≅ Rep.res H₁.subtype C₁ :=
    eqToIso hobj ≪≫ (Rep.resFunctor H₁.subtype).mapIso φ
  have hiso := TateCohomology.tateCohomologyIsoOfCompatiblePair e' φ'
  obtain ⟨hz, ⟨eB⟩⟩ := h (H₁.map (e : G₁ →* G₂))
  have hcard : Nat.card ↥H₁ = Nat.card ↥(H₁.map (e : G₁ →* G₂)) :=
    Nat.card_congr e'.toEquiv
  refine ⟨?_, ?_⟩
  · exact hz.of_iso (hiso 1).symm
  · refine ⟨?_⟩
    rw [hcard]
    exact ((hiso 2).symm.toLinearEquiv.toAddEquiv).trans eB

/-- **Deliverable 2, cocycle `c'`.**  The transported layer fundamental cocycle:
`fundamentalCocycleLayer fm K` pulled back along the third-iso `e = reciprocityQuotientEquiv`
and the rep-iso `layerQuotientInvariantsIso.inv` to a `2`-cocycle on
`(Rep.quotientToInvariants A U).quotientToInvariants Δ` over `Γ ⧸ Δ`. -/
-- blueprint.tex eq:finrec-infl-gamma (transported layer cocycle `c'` for `Δ = K/U`)
noncomputable def reciprocityCocycleLayer (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    cocycles₂ ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
      (reciprocityDelta U K)) := by
  classical
  haveI : Fintype (G ⧸ K.toSubgroup) := Fintype.ofFinite _
  exact (groupCohomology.mapCocycles₂ (reciprocityQuotientEquiv U K hUK).toMonoidHom
      (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv).hom
    (fundamentalCocycleLayer fm K.toOpenSubgroup)

omit [TotallyDisconnectedSpace G] in
/-- Unfolding equation of `reciprocityCocycleLayer`: the image of the layer fundamental cocycle of
`K` under `mapCocycles₂` along `e` and the layer-rep iso (the API consumers rewrite with instead
of unfolding the definition). -/
theorem reciprocityCocycleLayer_eq (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    reciprocityCocycleLayer fm U K hUK
      = (groupCohomology.mapCocycles₂ (reciprocityQuotientEquiv U K hUK).toMonoidHom
          (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv).hom
        (fundamentalCocycleLayer fm K.toOpenSubgroup) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 2, class module.**  `B^Δ = (Rep.quotientToInvariants A U).quotientToInvariants Δ`
is a class module for `Γ ⧸ Δ`: transport `fixedRep_isClassModule` for `K`
(`Rep.quotientToInvariants A K` is a class module for `G ⧸ K`) across the group iso
`e : Γ ⧸ Δ ≃* G ⧸ K` and the layer-rep iso `layerQuotientInvariantsIso`. -/
-- blueprint.tex cf:inv-map (ii) (`B^Δ` is a class module, via `e` and layer-rep iso)
theorem reciprocityLayer_isClassModule (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)] :
    IsClassModule ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
      (reciprocityDelta U K)) := by
  classical
  let : Fintype (G ⧸ K.toSubgroup) := Fintype.ofFinite _
  let : Fintype (G ⧸ (K.toOpenSubgroup : Subgroup G)) := Fintype.ofFinite _
  exact isClassModule_of_mulEquiv (reciprocityQuotientEquiv U K hUK)
    (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).symm
    (fixedRep_isClassModule fm K.toOpenSubgroup)

/-- The **inverse coefficient morphism** `res e⁻¹ (B^Δ) ⟶ C^K` for the layer-rep
identification: the identity-on-`A`-vectors linear map
`layerQuotientInvariantsLinearEquiv`, now a `G ⧸ K`-equivariant morphism (source
restricted along `e⁻¹ = (reciprocityQuotientEquiv).symm`).  Equivariance is read
off `layerQuotientInvariantsIso.hom`'s equivariance at `e⁻¹ q`, using `e (e⁻¹ q) = q`. -/
-- blueprint.tex cf:rec (inverse layer-rep coefficient morphism `res e⁻¹ (B^Δ) ⟶ C^K`)
noncomputable def reciprocityLayerCoeffHomInv (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    Rep.res (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom
        ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants (reciprocityDelta U K)) ⟶
      Rep.quotientToInvariants A K.toSubgroup :=
  -- `res e⁻¹ (B^Δ) ⟶ C^K`: `resFunctor e⁻¹` applied to the layer-rep iso, then an
  -- `eqToHom` reindexing `res (e ∘ e⁻¹) C^K = res id C^K` (`e ∘ e⁻¹ = id`).  The
  -- reindexing target is kept in `Rep.res (MonoidHom.id _)` form (defeq to `C^K`)
  -- so that `reciprocityLayerCohMap_section` can discharge the `eqToHom` factor with
  -- the `res`-to-`res` lemma `TateCohomology.hom_eqToHom_res_apply`.
  (Rep.resFunctor (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom).map
      (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).hom ≫
    eqToHom (by
      have hfg : (reciprocityQuotientEquiv U K hUK).toMonoidHom.comp
          (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom = MonoidHom.id _ := by
        ext x; simp
      change Rep.res ((reciprocityQuotientEquiv U K hUK).toMonoidHom.comp
          (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom)
          (Rep.quotientToInvariants A K.toSubgroup)
        = Rep.res (MonoidHom.id (G ⧸ K.toSubgroup))
          (Rep.quotientToInvariants A K.toSubgroup)
      rw [hfg])

-- A transparent wrapper (the composite `(resFunctor e⁻¹).map iso.hom ≫ eqToHom _`): tagged so
-- consumers read the composite at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] reciprocityLayerCoeffHomInv

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The transported layer cohomology map `H²(G/K, C^K) → H²(Γ/Δ, B^Δ)`
(`groupCohomology.map` along `e = reciprocityQuotientEquiv` and the layer-rep iso)
admits the reverse map `groupCohomology.map e⁻¹ (reciprocityLayerCoeffHomInv)` as a
section: their composite is the identity of `H²(Γ/Δ, B^Δ)` (functoriality of
`groupCohomology.map` via `map_comp`, with `e⁻¹ ∘ e = id` and the two coefficient
morphisms composing to the identity). -/
-- blueprint.tex cf:rec (the layer change-of-group map is split epi, section via e⁻¹)
theorem reciprocityLayerCohMap_section (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    groupCohomology.map (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom
        (reciprocityLayerCoeffHomInv U K hUK) 2 ≫
      groupCohomology.map (reciprocityQuotientEquiv U K hUK).toMonoidHom
        (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv 2
      = 𝟙 (groupCohomology ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
          (reciprocityDelta U K)) 2) := by
  have hf : (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom.comp
      (reciprocityQuotientEquiv U K hUK).toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  rw [← groupCohomology.map_comp]
  refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hf ?_ 2)
    (groupCohomology.map_id (n := 2))
  apply DFunLike.coe_injective
  funext x
  simp only [reciprocityLayerCoeffHomInv]
  rw [Rep.hom_comp]
  simp only [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.coe_toLinearMap]
  have hP : Rep.res ((reciprocityQuotientEquiv U K hUK).toMonoidHom.comp
        (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom)
        (Rep.quotientToInvariants A K.toSubgroup)
      = Rep.res (MonoidHom.id (G ⧸ K.toSubgroup)) (Rep.quotientToInvariants A K.toSubgroup) := by
    have hfg : (reciprocityQuotientEquiv U K hUK).toMonoidHom.comp
        (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom = MonoidHom.id _ := by
      ext y; simp
    rw [hfg]
  erw [TateCohomology.hom_eqToHom_res_apply hP]
  exact congrFun (congrArg (fun m => ⇑(Rep.Hom.hom m))
    (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).hom_inv_id) x

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The transported layer cohomology map is surjective.**  Immediate from
`reciprocityLayerCohMap_section` (a right section exhibits surjectivity). -/
-- blueprint.tex cf:rec (transported layer change-of-group map is surjective)
theorem reciprocityLayerCohMap_surjective (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    Function.Surjective
      (groupCohomology.map (reciprocityQuotientEquiv U K hUK).toMonoidHom
        (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv 2).hom := by
  intro y
  refine ⟨(groupCohomology.map (reciprocityQuotientEquiv U K hUK).symm.toMonoidHom
      (reciprocityLayerCoeffHomInv U K hUK) 2).hom y, ?_⟩
  have h2 := congrArg (fun m => m.hom y) (reciprocityLayerCohMap_section (A := A) U K hUK)
  simp only [ModuleCat.hom_comp] at h2
  exact h2

/-- A surjective additive map sends a generator of the whole group to a generator of the whole
group. -/
private lemma zmultiples_map_eq_top_of_surjective {M N : Type*} [AddGroup M] [AddGroup N]
    (f : M →+ N) (hf : Function.Surjective f) {x : M}
    (hx : AddSubgroup.zmultiples x = ⊤) : AddSubgroup.zmultiples (f x) = ⊤ := by
  rw [← AddMonoidHom.map_zmultiples, hx, AddSubgroup.map_top_of_surjective f hf]

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 2, fundamental class.**  The Tate class of the transported cocycle
`c' = reciprocityCocycleLayer` is a fundamental class of `B^Δ`: transport
`fundamentalCocycleLayer_isFundamental` for `K` across `e` and the layer-rep iso. -/
-- blueprint.tex cf:inv-map (ii) (transported layer cocycle is fundamental)
theorem reciprocityLayer_isFundamental (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)] :
    IsFundamentalClass ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
        (reciprocityDelta U K))
      (tateClassOfCocycle _ (reciprocityCocycleLayer fm U K hUK)) := by
  -- Length (~40 lines): transport the generator property of `γ_K` across three surjections
  -- (`eK`, the layer map, `eB`); the repeated `map_zmultiples` + `map_top_of_surjective` step is
  -- extracted as `zmultiples_map_eq_top_of_surjective`. Strategy direct; the cocycle step uses the
  -- API lemma `reciprocityCocycleLayer_eq`.
  classical
  let : Fintype (G ⧸ K.toSubgroup) := Fintype.ofFinite _
  set B := (Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
    (reciprocityDelta U K) with hB
  set AK := Rep.quotientToInvariants A K.toSubgroup with hAK
  set eK := tateCohomologyIsoGroupCohomology AK 2 with heK
  set eB := tateCohomologyIsoGroupCohomology B 2 with heB
  set gammaK := fundamentalClassLayer fm K.toOpenSubgroup with hgammaK
  have hgenGamma : AddSubgroup.zmultiples gammaK = ⊤ := by
    have hfund := fundamentalClassLayer_isFundamental fm K.toOpenSubgroup
    rw [IsFundamentalClass] at hfund
    have hsurjK : Function.Surjective eK.hom.hom := by
      intro y
      refine ⟨eK.inv.hom y, ?_⟩
      simp
    have hgen := zmultiples_map_eq_top_of_surjective eK.hom.hom.toAddMonoidHom hsurjK hfund
    have hval : eK.hom.hom.toAddMonoidHom (eK.inv.hom gammaK) = gammaK := by
      simp
    rwa [hval] at hgen
  have hc' : (groupCohomology.H2π B).hom (reciprocityCocycleLayer fm U K hUK)
      = (groupCohomology.map (reciprocityQuotientEquiv U K hUK).toMonoidHom
          (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv 2).hom
            gammaK := by
    have hcomp := groupCohomology.H2π_comp_map_apply
      (reciprocityQuotientEquiv U K hUK).toMonoidHom
      (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv
      (fundamentalCocycleLayer fm K.toOpenSubgroup)
    rw [fundamentalCocycleLayer_H2π fm K.toOpenSubgroup] at hcomp
    rw [reciprocityCocycleLayer_eq]
    exact hcomp.symm
  have hsurjE := reciprocityLayerCohMap_surjective (A := A) U K hUK
  have hgenc' : AddSubgroup.zmultiples
      ((groupCohomology.H2π B).hom (reciprocityCocycleLayer fm U K hUK)) = ⊤ := by
    rw [hc']
    exact zmultiples_map_eq_top_of_surjective
      (groupCohomology.map (reciprocityQuotientEquiv U K hUK).toMonoidHom
        (layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK)).inv
        2).hom.toAddMonoidHom hsurjE hgenGamma
  rw [IsFundamentalClass, tateClassOfCocycle]
  have hsurjB : Function.Surjective eB.inv.hom := by
    intro y
    refine ⟨eB.hom.hom y, ?_⟩
    simp
  exact zmultiples_map_eq_top_of_surjective eB.inv.hom.toAddMonoidHom hsurjB hgenc'

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Index/scalar match** (proof: `class-formations-9-1-2-2-3-1`).  The size of
the layer subgroup `Δ = K/U ≤ Γ = G/U` equals the relative index `[K:U]`. -/
-- blueprint.tex eq:finrec-infl-gamma (#Δ = #(K/U) = [K:U])
theorem reciprocityDelta_natCard_eq_relIndex (U K : OpenNormalSubgroup G) (_hUK : U ⟶ K) :
    Nat.card (reciprocityDelta U K) = (U.toSubgroup).relIndex (K.toSubgroup) := by
  -- `Δ = K.map (mk' U)`, and `Nat.card (K.map f) = f.ker.relIndex K`
  -- (`Subgroup.relIndex_ker`); here `ker (mk' U) = U` (`QuotientGroup.ker_mk'`).
  rw [reciprocityDelta, ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

omit [TotallyDisconnectedSpace G] in
/-- **Bridge identity (a)** (proof: `class-formations-9-1-2-2-3-2`).  The finite
`tateInf2` of the transported layer fundamental class equals the positive-range
comparison image of the profinite `inf(γ_K)`. -/
-- blueprint.tex eq:finrec-infl-gamma (tateInf2 ↔ inflationMap bridge, part (a))
theorem reciprocityLayer_tateInf2_eq_inflation (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite (G ⧸ U.toSubgroup)]
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)] :
    (ClassFieldTheory.tateInf2 (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K)).hom
        (tateClassOfCocycle _ (reciprocityCocycleLayer fm U K hUK))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U.toSubgroup) 2).inv.hom
          ((ContinuousCohomology.inflationMap (A := A) (reciprocity_le_toSubgroup U K hUK) 2).hom
            (fundamentalClassLayer fm K.toOpenSubgroup)) := by
  -- Length (~67 lines): necessary — (1) the transported class, (2) the composite
  -- `map e φ.inv ≫ inf = inflationMap` on coefficients, (3) unfolding `tateInf2` and cancelling the
  -- comparison iso. Step (1) duplicates `reciprocityLayer_isFundamental`'s `hc'`: it is one rewrite
  -- with `reciprocityCocycleLayer_eq` + `H2π_comp_map_apply`, below extraction value. Step (2) is
  -- the candidate if a second consumer appears. Strategy direct, not circular.
  classical
  let : Fintype (G ⧸ K.toSubgroup) := Fintype.ofFinite _
  set e := reciprocityQuotientEquiv U K hUK with hedef
  set φ := layerQuotientInvariantsIso A (reciprocity_le_toSubgroup U K hUK) with hφdef
  set gammaK := fundamentalClassLayer fm K.toOpenSubgroup with hgdef
  -- (1) `[c'] = inf-transported γ_K` (reuse of `reciprocityLayer_isFundamental`'s `hc'`).
  have hc' : (groupCohomology.H2π ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
          (reciprocityDelta U K))).hom (reciprocityCocycleLayer fm U K hUK)
      = (groupCohomology.map e.toMonoidHom φ.inv 2).hom gammaK := by
    have hcomp := groupCohomology.H2π_comp_map_apply e.toMonoidHom φ.inv
      (fundamentalCocycleLayer fm K.toOpenSubgroup)
    rw [fundamentalCocycleLayer_H2π fm K.toOpenSubgroup] at hcomp
    rw [reciprocityCocycleLayer_eq]
    exact hcomp.symm
  -- (2) The composite `map e φ.inv ≫ inf` equals the profinite finite-layer `inflationMap`.
  have hcompose :
      groupCohomology.map e.toMonoidHom φ.inv 2
          ≫ TateCohomology.inf (Rep.quotientToInvariants A U.toSubgroup) (reciprocityDelta U K) 2
        = ContinuousCohomology.inflationMap (A := A) (reciprocity_le_toSubgroup U K hUK) 2 := by
    -- Extract the coefficient inclusion from `TateCohomology.inf` itself (rather than
    -- re-elaborating `Rep.ofHom …`, which triggers the `ℤ`-module diamond).
    obtain ⟨incl, hinf, hval⟩ :
        ∃ incl, TateCohomology.inf (Rep.quotientToInvariants A U.toSubgroup)
              (reciprocityDelta U K) 2
            = groupCohomology.map (QuotientGroup.mk' (reciprocityDelta U K)) incl 2
          ∧ ∀ y, incl.hom y = (y : (Rep.quotientToInvariants A U.toSubgroup)) :=
      ⟨_, rfl, fun _ => rfl⟩
    rw [hinf, ContinuousCohomology.inflationMap]
    -- Build the composite via a fully-applied `map_comp` term (defeq bridges the
    -- `reciprocityDelta`/`K.map (mk' U)` middle-object forms), then `map_hom_congr`.
    refine Eq.trans (groupCohomology.map_comp e.toMonoidHom
      (QuotientGroup.mk' (reciprocityDelta U K)) φ.inv incl 2).symm ?_
    refine groupCohomology.map_congr (reciprocityQuotientEquiv_comp_mk' U K hUK) ?_ 2
    apply DFunLike.coe_injective
    funext x
    rw [Rep.hom_comp]
    simp only [Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
      Representation.IntertwiningMap.coe_toLinearMap]
    apply Subtype.ext
    refine Eq.trans (congrArg (fun z : (Rep.quotientToInvariants A U.toSubgroup) => (z : A))
      (hval (φ.inv.hom x))) ?_
    rw [hφdef, layerQuotientInvariantsIso_inv_hom_coe]
    rfl
  have hcs := congrArg (fun m => m.hom gammaK) hcompose
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcs
  -- (3) Unfold `tateInf2`/`tateClassOfCocycle`, cancel `isoQ.hom ∘ isoQ.inv`, assemble.
  unfold ClassFieldTheory.tateInf2 tateClassOfCocycle
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  set isoQ := tateCohomologyIsoGroupCohomology
    ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants (reciprocityDelta U K)) 2
    with hisoQ
  have hcancel : ∀ y, isoQ.hom.hom (isoQ.inv.hom y) = y := fun y => by
    simp
  -- `inner` is stated in the goal's `reciprocityDelta`-typed form; the `congrArg`
  -- feeds `hc'` (whose RHS lives in the defeq `K.map (mk' U)` form) through the
  -- function `inf.hom`, avoiding a motive over the two syntactic subgroup forms.
  have inner : (TateCohomology.inf (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K) 2).hom
        ((groupCohomology.H2π ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
            (reciprocityDelta U K))).hom (reciprocityCocycleLayer fm U K hUK))
      = (ContinuousCohomology.inflationMap (A := A) (reciprocity_le_toSubgroup U K hUK) 2).hom
          gammaK :=
    (congrArg
      (fun z => (TateCohomology.inf (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K) 2).hom z)
      hc').trans hcs
  rw [hcancel, inner]

-- The statement's hypothesis `hUK` is unused by the proof; renaming it changes the `port-source`
-- signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Bridge identity (b)** (proof: `class-formations-9-1-2-2-3-2`).  The finite
fundamental cocycle class of `U` corresponds, under the positive-range comparison
`tateCohomologyIsoGroupCohomology`, to the profinite `fundamentalClassLayer fm U`. -/
-- blueprint.tex eq:finrec-infl-gamma (tateInf2 ↔ inflationMap bridge, part (b))
theorem reciprocityLayer_tateClass_eq (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite (G ⧸ U.toSubgroup)] :
    tateClassOfCocycle (Rep.quotientToInvariants A U.toSubgroup)
        (fundamentalCocycleLayer fm U.toOpenSubgroup)
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U.toSubgroup) 2).inv.hom
          (fundamentalClassLayer fm U.toOpenSubgroup) := by
  rw [tateClassOfCocycle, fundamentalCocycleLayer_H2π fm U.toOpenSubgroup]

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable 2, `eq:finrec-infl-gamma`.**  The fundamental-class inflation
relation for the layers: `inf(γ_{Γ/Δ}) = (#Δ)·γ_Γ` in `Ĥ²(Γ, B)`, i.e.
`InflGammaRel B Δ (fundamentalCocycleLayer fm U) c'`.  This is the finite
`tateInf2`/`tateClassOfCocycle` form of the profinite inflation compatibility
`inflationMap_fundamentalClassLayer` (`inf(γ_K) = [K:U]·γ_U`, `InvMap.lean`),
using `#Δ = Nat.card (K/U) = (U:Subgroup G).relIndex K = [K:U]`. -/
-- blueprint.tex eq:finrec-infl-gamma (inf(γ_{Γ/Δ}) = #Δ·γ_Γ; cf. inflationMap)
theorem reciprocityLayer_inflGammaRel (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite (G ⧸ U.toSubgroup)]
    [Finite ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K)] :
    ClassFieldTheory.InflGammaRel (Rep.quotientToInvariants A U.toSubgroup)
      (reciprocityDelta U K)
      (fundamentalCocycleLayer fm U.toOpenSubgroup) (reciprocityCocycleLayer fm U K hUK) := by
  classical
  -- **Machine-checked reduction** of the `eq:finrec-infl-gamma` layer identity to
  -- three strictly smaller obligations (index match `-3-1`, and the two
  -- `tateInf2 ↔ inflationMap` bridge identities `-3-2`).  The glue below performs
  -- genuine work: it *consumes* the already-proved profinite inflation
  -- compatibility `inflationMap_fundamentalClassLayer` (`inf(γ_K) = [K:U]·γ_U`),
  -- the ℤ-linearity of the positive-range comparison `tateCohomologyIsoGroupCohomology`,
  -- and rewrites the scalar `Nat.card Δ ↦ [K:U]` via the index lemma.
  unfold ClassFieldTheory.InflGammaRel
  -- `U ≤ K` on the underlying open subgroups (for `inflationMap_fundamentalClassLayer`).
  have hle : U.toOpenSubgroup ≤ K.toOpenSubgroup := reciprocity_le_toSubgroup U K hUK
  -- Bridge (a): the finite `tateInf2` of the transported layer class equals the
  -- Tate image of the profinite `inf(γ_K)`.
  rw [reciprocityLayer_tateInf2_eq_inflation fm U K hUK]
  -- `inf(γ_K) = [K:U]·γ_U` on the profinite side (already proved, `InvMap.lean`),
  -- rewritten to match the exact `inflationMap` proof term produced by bridge (a).
  have hinf :
      (ContinuousCohomology.inflationMap (A := A) (reciprocity_le_toSubgroup U K hUK) 2).hom
          (fundamentalClassLayer fm K.toOpenSubgroup)
        = ((U.toSubgroup).relIndex (K.toSubgroup)) • fundamentalClassLayer fm U.toOpenSubgroup := by
    have h := inflationMap_fundamentalClassLayer fm K.toOpenSubgroup U.toOpenSubgroup hle
    convert h using 2
  rw [hinf, map_nsmul, reciprocityLayer_tateClass_eq fm U K hUK,
    reciprocityDelta_natCard_eq_relIndex U K hUK]

end ClassFieldTheory
