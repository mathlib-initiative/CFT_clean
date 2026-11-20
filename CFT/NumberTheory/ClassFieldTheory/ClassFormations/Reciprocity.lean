/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AStationaryLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AStationaryLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomStationaryLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDegOneTNPontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTatePosColimitLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLimitLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLimitLegConeLeg

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateProfiniteTarget

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginColimitLimitGeneral

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginLimitColimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerData

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityLayerProj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflationBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityDomainBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityRecNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WholeGroupLayers

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation

public import CFT.RepresentationTheory.Homological.ContCohomology.Abelianization

public import CFT.RepresentationTheory.Homological.ContCohomology.FunctorLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HMinusTwoAbelianization

public import CFT.RepresentationTheory.Homological.ContCohomology.HTwoProfiniteZ

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Part 9: the reciprocity homomorphism `rec = rec_G : C^G → Gᵃᵇ` (`cf:rec`, HEADLINE)

For a class formation `(G, C)` — a `FormationModule A` on a discrete `G`-module
`A` with `G` profinite — the blueprint's **reciprocity homomorphism** is the
projective-limit assembly of the compatible finite-layer reciprocity maps

  `rec_{G/U} : C^G → (G/U)ᵃᵇ`,   `U ◁ G` open normal,

into a single map `rec : C^G → Gᵃᵇ`, where `Gᵃᵇ = varprojlim_U (G/U)ᵃᵇ` is the
profinite abelianization (`ContinuousCohomology.profiniteAbelianization`, foundations `H-2-ab`).

## Construction

* `recLayerHom fm U : C^G →+ Additive ((G/U)ᵃᵇ)` — the finite-layer reciprocity
  map, read on the blueprint domain `C^G = A.ρ.invariants`.  It is the composite
  of the domain identification `cohH0FixedIsoInvariants` (`H⁰(C^U) ≅ C^G`,
  `ReciprocityLayerData.lean`, `class-formations-4-1-1`) with the finite
  reciprocity homomorphism `ClassFieldTheory.finiteRec` applied to the layer class
  module `Rep.quotientToInvariants A U` and its fundamental cocycle `fundamentalCocycleLayer`.

* `recToLimit fm : C^G →+ Additive (varprojlim_U (G/U)ᵃᵇ)` — the U-indexed family
  `recLayerHom fm U`, assembled into the projective limit.  The cone-naturality
  obligation `F.map π ∘ rec_{G/U'} = rec_{G/U}` (compatibility along the transition
  maps `(G/U')ᵃᵇ → (G/U)ᵃᵇ`) is the rec-form of `prop:finrec-inflation`
  (`finrec_rec_inflation`, `ClassFieldTheory.Inflation`); it is proved here as
  `recLayer_compatible`.

* `rec fm : C^G →+ Additive (Gᵃᵇ)` — compose with the inverse of the cone
  isomorphism `Gᵃᵇ ≃* varprojlim_U (G/U)ᵃᵇ` (`abelianizedLimitMulEquiv`, from
  `toAbelianizedLimit_injective`/`_surjective`).

## Statements (`cf:rec`)

* `rec_denseRange` — `rec` has **dense image** in `Gᵃᵇ` (each finite-layer
  `rec_{G/U}` is surjective, `rec_surjective`, and the cone has dense range,
  `denseRange_toAbelianizedLimit`, via `dense_of_forall_exists_val_eq`).
* `rec_ker` — `ker rec = N_G C` (`universalNorms`): `rec x = 0 ↔ (x : A) ∈ N_G C`
  (finite-layer `rec_ker` = `N_{G/U}C^U` at each layer, intersected via
  `mem_universalNorms`).

## Reuse / faithfulness

`Gᵃᵇ` (`ContinuousCohomology.profiniteAbelianization`), the cone `toAbelianizedLimit` and its
components `abelianizedProj`, the diagram `abelianizedDiagram` are imported from
Part foundations (`ContinuousCohomology.Abelianization`); the finite reciprocity
map `ClassFieldTheory.finiteRec` with `rec_surjective`/`rec_ker` from Part 6; the
domain bridge `cohH0FixedIsoInvariants` and cocycle `fundamentalCocycleLayer`
from `class-formations-4-1-1`; the universal norms `universalNorms` from
`UniversalNorms.lean`.  No cross-part object is re-proxied here.  The reciprocity
map is treated additively (`Additive (·)ᵃᵇ`), matching the finite-layer map whose
codomain is `Additive (Group.Abelianization (G/U))`; multiplicatively it is
`Additive.toMul ∘ rec : C^G → Gᵃᵇ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology
open ContinuousCohomology.profiniteAbelianization

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `C^G = A.ρ.invariants`, the module of `G`-invariants of the class module,
with the representation's own `ℤ`-module instance `A.hV2` pinned (to avoid the
`Module ℤ`-diamond `AddCommGroup.toIntModule` vs `A.hV2` on `↑A`).  This is the
blueprint domain of the reciprocity homomorphism, the same object as
`universalNorms`'s ambient invariants. -/
noncomputable abbrev classInv (A : Rep ℤ G) : Type :=
  @Representation.invariants ℤ G A.V _ _ _ A.hV2 A.ρ

/-! ## The cone isomorphism `Gᵃᵇ ≃* varprojlim_U (G/U)ᵃᵇ` -/

/-- The finite-layer cone isomorphism `Gᵃᵇ ≃* varprojlim_U (G/U)ᵃᵇ`, bundled from
the bijective cone map `toAbelianizedLimit` (`foundations:H-2-ab`).  This is the
multiplicative-group form of `continuousMulEquivAbelianizedLimit` landing in the
*explicit* limit `ProfiniteGrp.limit (abelianizedDiagram G)` (whose elements are
compatible families), the form the reciprocity assembly consumes. -/
-- blueprint.tex foundations:H-2-ab (Gᵃᵇ ≅ varprojlim_U (G/U)ᵃᵇ), cone form for cf:rec
noncomputable def abelianizedLimitMulEquiv :
    ContinuousCohomology.profiniteAbelianization G ≃* ProfiniteGrp.limit (abelianizedDiagram G) :=
  MulEquiv.ofBijective (toAbelianizedLimit G)
    ⟨toAbelianizedLimit_injective G, toAbelianizedLimit_surjective G⟩

/-- The cone isomorphism `abelianizedLimitMulEquiv` is the cone map `toAbelianizedLimit`. -/
theorem abelianizedLimitMulEquiv_apply (x : ContinuousCohomology.profiniteAbelianization G) :
    abelianizedLimitMulEquiv x = toAbelianizedLimit G x :=
  rfl

/-! ## The finite-layer reciprocity map read on `C^G` -/

/-- **The finite-layer reciprocity map `rec_{G/U} : C^G → (G/U)ᵃᵇ`** (`cf:rec`).
For an open normal `U ◁ G`, this is `ClassFieldTheory.finiteRec` applied to the
layer class module `C^U = Rep.quotientToInvariants A U` with its fundamental cocycle
`fundamentalCocycleLayer fm U`, read on the blueprint domain `C^G` via the domain
identification `cohH0FixedIsoInvariants` (`H⁰(C^U) ≅ C^G`).  Written additively,
matching the finite-layer codomain `Additive (Group.Abelianization (G/U))`. -/
-- blueprint.tex cf:rec (finite-layer reciprocity map `rec_{G/U}`)
noncomputable def recLayerHom {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenNormalSubgroup G) :
    classInv A →+
      Additive (Group.Abelianization (G ⧸ U.toSubgroup)) := by
  haveI : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
  exact ((ClassFieldTheory.finiteRec (Rep.quotientToInvariants A U.toSubgroup)
        (fundamentalCocycleLayer fm U.toOpenSubgroup)
        (fixedRep_isClassModule fm U.toOpenSubgroup)
        (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)).hom.comp
      (cohH0FixedIsoInvariants A U.toSubgroup).inv.hom).toAddMonoidHom

-- A transparent wrapper (the composite `rec.hom ∘ iso.inv.hom` of known linear maps, with the
-- layer's `Fintype`/`DecidableEq` instances pinned): tagged so consumers read it at `.implicit`.
attribute [implicit_reducible] recLayerHom

omit [TotallyDisconnectedSpace G] in
/-- Each finite-layer reciprocity map `recLayerHom fm U : C^G → (G/U)ᵃᵇ` is
surjective: it is the composite of the surjection `ClassFieldTheory.finiteRec`
(`rec_surjective`) with the isomorphism `cohH0FixedIsoInvariants A U`. -/
-- blueprint.tex cf:rec (finite-layer surjectivity, from prop:finrec-rec-surj-ker)
theorem recLayerHom_surjective {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenNormalSubgroup G) : Function.Surjective (recLayerHom fm U) := by
  -- Unfold to the composite `⇑rec.hom ∘ ⇑iso.inv.hom`, then use surjectivity of
  -- each factor.  Leaving the `rec` arguments as `_` lets unification pick the
  -- exact `Fintype`/`DecidableEq` instances baked into `recLayerHom`.
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
  simp only [recLayerHom, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp]
  refine Function.Surjective.comp (ClassFieldTheory.finiteRec_surjective _ _ _ _) ?_
  -- `iso.inv.hom` is surjective, being the inverse of an isomorphism.
  intro y
  refine ⟨(cohH0FixedIsoInvariants A U.toSubgroup).hom.hom y, ?_⟩
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Cone naturality of the finite-layer reciprocity maps** (`cf:rec`).  The
family `recLayerHom fm U` is compatible with the transition maps
`(abelianizedDiagram G).map π : (G/U)ᵃᵇ → (G/K)ᵃᵇ` of the inverse system: this is
the rec-form of `prop:finrec-inflation` (`finrec_rec_inflation`,
`ClassFieldTheory.Inflation`), i.e. `rec` commutes with inflation. -/
-- blueprint.tex cf:rec / prop:finrec-inflation (cone naturality of `rec_{G/U}`)
theorem recLayer_compatible {A : Rep ℤ G} (fm : FormationModule A)
    (x : classInv A) ⦃U K : OpenNormalSubgroup G⦄ (π : U ⟶ K) :
    (abelianizedDiagram G).map π (Additive.toMul (recLayerHom fm U x))
      = Additive.toMul (recLayerHom fm K x) := by
  -- Length (~65 lines, rule 6): a four-step `Eq.trans` chain (codomain match, `pr Δ`,
  -- change-of-group naturality, domain match), each step one of the extracted bridge lemmas
  -- (`abelianizedDiagram_map_apply`, `finrec_rec_inflation`, `rec_layer_naturality`,
  -- `cohH0FixedIsoInvariants_recDomain`); the bulk is their explicit arguments and the
  -- instance pinning that `recLayerHom`'s baked `Fintype.ofFinite`/`Classical.decEq` force.
  -- No further general lemma; the strategy is direct, not circular.
  classical
  -- Instances baked into `recLayerHom` at both layers (`Fintype.ofFinite`/`Classical.decEq`);
  -- pinning them here makes the `rec`s produced by the bridge lemmas defeq-match.
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
  let : Fintype (G ⧸ K.toSubgroup) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ K.toSubgroup) := Classical.decEq _
  let : Fintype ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K) := Classical.decEq _
  -- Domain-identification triangle (`class-formations-9-1-3`), evaluated at `x`:
  --   `rdt.hom (IQ.inv (iU.inv x)) = iK.inv x`  (with `w := IQ.inv (iU.inv x)`).
  have hdom := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (cohH0FixedIsoInvariants_recDomain A U K (reciprocity_le_toSubgroup U K π))) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hdom
  -- `finrec_rec_inflation` (`prop:finrec-inflation`, rec-form), evaluated at `w`:
  --   `recBΔ.hom w = (pr Δ).hom (recU.hom (iU.inv x))`  (the `IQ.hom ∘ IQ.inv` cancels).
  have hfr := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ClassFieldTheory.finrec_rec_inflation (Rep.quotientToInvariants A U.toSubgroup)
      (reciprocityDelta U K) (fundamentalCocycleLayer fm U.toOpenSubgroup)
      (reciprocityCocycleLayer fm U K π)
      (fixedRep_isClassModule fm U.toOpenSubgroup)
      (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup)
      (reciprocityLayer_isClassModule fm U K π)
      (reciprocityLayer_isFundamental fm U K π)
      (reciprocityLayer_inflGammaRel fm U K π)))
    ((ClassFieldTheory.invariantsQuotientId (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K)).inv.hom
      ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply] at hfr
  -- Change-of-group naturality of `rec` under the layer iso `e` (`class-formations-9-1-4`),
  -- evaluated at `w`.
  have hnat := rec_layer_naturality fm U K π
    ((ClassFieldTheory.invariantsQuotientId (Rep.quotientToInvariants A U.toSubgroup)
        (reciprocityDelta U K)).inv.hom
      ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x))
  -- `pr Δ` on the `Additive` codomain is `Group.Abelianization.map (mk' Δ)` (definitional),
  -- so `Group.Abelianization.map (mk' Δ) (toMul (recLayerHom fm U x)) = toMul (recBΔ.hom w)`.
  have hpr : Group.Abelianization.map (QuotientGroup.mk' (reciprocityDelta U K))
        (Additive.toMul (recLayerHom fm U x))
      = Additive.toMul
          ((ClassFieldTheory.finiteRec
              ((Rep.quotientToInvariants A U.toSubgroup).quotientToInvariants
                (reciprocityDelta U K))
              (reciprocityCocycleLayer fm U K π)
              (reciprocityLayer_isClassModule fm U K π)
              (reciprocityLayer_isFundamental fm U K π)).hom
            ((ClassFieldTheory.invariantsQuotientId (Rep.quotientToInvariants A U.toSubgroup)
                (reciprocityDelta U K)).inv.hom
              ((cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x))) := by
    rw [hfr]; rfl
  -- Assemble in term mode with explicit `Eq.trans` (the `calc`/`Trans` synthesis is
  -- too rigid across the profinite-coercion type of `(abelianizedDiagram G).map π`;
  -- `Eq.trans` unifies the carrier type up to defeq).  The chain is: codomain match
  -- (`class-formations-9-1-1`) → `pr Δ` on `Additive` (via `hpr`) → change-of-group
  -- naturality `hnat` → domain match `hdom` (last step closes by defeq of `recLayerHom`).
  refine Eq.trans (abelianizedDiagram_map_apply U K π
    (Additive.toMul (recLayerHom fm U x))) ?_
  refine Eq.trans (abelianizationMap_reciprocityQuotientEquiv_pr_apply U K π
    (Additive.toMul (recLayerHom fm U x))).symm ?_
  refine Eq.trans
    (congrArg (Group.Abelianization.map (reciprocityQuotientEquiv U K π).toMonoidHom) hpr) ?_
  refine Eq.trans hnat ?_
  exact congrArg (fun z => Additive.toMul
    ((ClassFieldTheory.finiteRec (Rep.quotientToInvariants A K.toSubgroup)
        (fundamentalCocycleLayer fm K.toOpenSubgroup)
        (fixedRep_isClassModule fm K.toOpenSubgroup)
        (fundamentalCocycleLayer_isFundamental fm K.toOpenSubgroup)).hom z)) hdom

/-! ## The projective-limit assembly -/

/-- **The reciprocity map into the explicit finite-layer limit** (`cf:rec`).  The
U-indexed family of finite-layer maps `recLayerHom fm U`, assembled — by cone
naturality (`recLayer_compatible`) — into a single homomorphism
`C^G →+ Additive (varprojlim_U (G/U)ᵃᵇ)`. -/
-- blueprint.tex cf:rec (projective-limit assembly of `rec_{G/U}`)
noncomputable def recToLimit {A : Rep ℤ G} (fm : FormationModule A) :
    classInv A →+ Additive (ProfiniteGrp.limit (abelianizedDiagram G)) where
  toFun x := Additive.ofMul
    ⟨fun U => Additive.toMul (recLayerHom fm U x), by
      intro U K π; exact recLayer_compatible fm x π⟩
  map_zero' := by
    refine congrArg Additive.ofMul (Subtype.ext (funext fun U => ?_))
    change Additive.toMul (recLayerHom fm U 0) = (1 : _)
    rw [map_zero]; rfl
  map_add' x y := by
    refine congrArg Additive.ofMul (Subtype.ext (funext fun U => ?_))
    change Additive.toMul (recLayerHom fm U (x + y))
        = Additive.toMul (recLayerHom fm U x) * Additive.toMul (recLayerHom fm U y)
    rw [map_add]; rfl

omit [TotallyDisconnectedSpace G] in
/-- `recToLimit fm x` is the compatible family of finite-layer maps `recLayerHom fm U x`. -/
theorem recToLimit_apply {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A) :
    recToLimit fm x = Additive.ofMul (⟨fun U => Additive.toMul (recLayerHom fm U x),
      fun _ _ π => recLayer_compatible fm x π⟩ : ProfiniteGrp.limit (abelianizedDiagram G)) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The `U`-coordinate of `recToLimit fm x` is the finite-layer map `recLayerHom fm U x`. -/
theorem recToLimit_apply_val {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A)
    (U : OpenNormalSubgroup G) :
    (Additive.toMul (recToLimit fm x)).val U = Additive.toMul (recLayerHom fm U x) :=
  rfl

/-- **The reciprocity homomorphism** `rec = rec_G : C^G → Gᵃᵇ` (`cf:rec`,
HEADLINE).  The projective-limit assembly `recToLimit fm` composed with the
inverse of the cone isomorphism `Gᵃᵇ ≃* varprojlim_U (G/U)ᵃᵇ`.  Written additively
(`Additive (Gᵃᵇ)`); the blueprint map `C^G → Gᵃᵇ` is `Additive.toMul ∘ rec`. -/
-- blueprint.tex cf:rec (the reciprocity homomorphism `rec_G : C^G → Gᵃᵇ`)
noncomputable def rec {A : Rep ℤ G} (fm : FormationModule A) :
    classInv A →+ Additive (ContinuousCohomology.profiniteAbelianization G) :=
  ((abelianizedLimitMulEquiv (G := G)).symm.toAdditive.toAddMonoidHom).comp (recToLimit fm)

/-- `rec fm` is the limit assembly `recToLimit fm` followed by the inverse cone isomorphism. -/
theorem rec_apply {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A) :
    rec fm x = (abelianizedLimitMulEquiv (G := G)).symm.toAdditive (recToLimit fm x) :=
  rfl

/-- The blueprint reciprocity map `C^G → Gᵃᵇ` in multiplicative form,
`α ↦ (α, G)`. -/
-- blueprint.tex cf:rec (multiplicative form `C^G → Gᵃᵇ`)
noncomputable def recMul {A : Rep ℤ G} (fm : FormationModule A)
    (x : classInv A) : ContinuousCohomology.profiniteAbelianization G :=
  Additive.toMul (rec fm x)

/-- `recMul fm x` is the inverse cone isomorphism applied to the limit assembly. -/
theorem recMul_eq {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A) :
    recMul fm x = (abelianizedLimitMulEquiv (G := G)).symm (Additive.toMul (recToLimit fm x)) :=
  rfl

/-- The cone map sends `recMul fm x` back to the limit assembly `recToLimit fm x`. -/
theorem toAbelianizedLimit_recMul {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A) :
    toAbelianizedLimit G (recMul fm x) = Additive.toMul (recToLimit fm x) := by
  rw [← abelianizedLimitMulEquiv_apply, recMul_eq, MulEquiv.apply_symm_apply]

/-! ## `cf:rec`: dense image and kernel -/

/-- **`cf:rec` (dense image).**  The reciprocity homomorphism `rec_G : C^G → Gᵃᵇ`
has **dense image**: each finite-layer `rec_{G/U}` is surjective
(`rec_surjective`) and the cone `Gᵃᵇ → varprojlim_U (G/U)ᵃᵇ` has dense range
(`denseRange_toAbelianizedLimit`), so the composite hits a dense set. -/
-- blueprint.tex cf:rec (rec_G has dense image in Gᵃᵇ)
theorem rec_denseRange {A : Rep ℤ G} (fm : FormationModule A) :
    Dense (Set.range (fun x : classInv A => recMul fm x)) := by
  -- The cone map `toAbelianizedLimit` is a continuous bijection between the
  -- compact `Gᵃᵇ` and the Hausdorff limit, hence a homeomorphism; density is
  -- preserved and reflected under it.
  let h : ContinuousCohomology.profiniteAbelianization G ≃ₜ
      ProfiniteGrp.limit (abelianizedDiagram G) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _
        ⟨toAbelianizedLimit_injective G, toAbelianizedLimit_surjective G⟩)
      (toAbelianizedLimit_continuous G)
  -- Under `h`, the image of `range recMul` is exactly `range glimit`, the range
  -- of the projective-limit assembly `x ↦ toMul (recToLimit fm x)`.
  have himg : h '' (Set.range (fun x : classInv A => recMul fm x))
      = Set.range (fun x : classInv A => (Additive.toMul (recToLimit fm x))) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun x => ?_)
    -- `h (recMul fm x) = toAbelianizedLimit (recMul fm x) = toMul (recToLimit fm x)`
    -- because `recMul = toAbelianizedLimit.symm ∘ (toMul ∘ recToLimit)`.
    exact toAbelianizedLimit_recMul fm x
  rw [← h.isDenseEmbedding.dense_image, himg]
  -- It remains to show `range glimit` is dense in the limit: each coordinate is realised,
  -- since each finite-layer `recLayerHom fm m` is surjective.
  refine dense_of_forall_exists_val_eq G _ fun m y => ?_
  obtain ⟨x, hx⟩ := recLayerHom_surjective fm m (Additive.ofMul y)
  exact ⟨_, ⟨x, rfl⟩, by rw [recToLimit_apply_val, hx]; rfl⟩

-- blueprint.tex cf:rec (ker rec_G = N_G C)

omit [TotallyDisconnectedSpace G] in
/-- **Norm bridge on `C^G`** (`cf:rec`, step 2 of `recLayerHom_eq_zero_iff`).  Across the
domain identification `cohH0FixedIsoInvariants` (`H⁰(C^U) ≅ C^G`), the layer norm submodule
`normSubmodule (A^U)` (the image of `tateH0Norm`) corresponds to `normImage A U` (the image of
`Representation.norm`): both are `N_{G/U}C^U`.  Independent of the formation module. -/
theorem cohH0FixedIsoInvariants_inv_mem_normSubmodule_iff (A : Rep ℤ G)
    (U : OpenNormalSubgroup G) (x : classInv A) :
    letI : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
    letI : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
    (cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x
        ∈ ClassFieldTheory.normSubmodule (Rep.quotientToInvariants A U.toSubgroup) ↔
      (x : A) ∈ normImage A U := by
  -- Length (~70 lines, rule 6): the transport of `range tateH0Norm` across the two `H0Iso`s
  -- and `fixedInvariantsEquiv`, then the concrete-norm description of
  -- `range normCoinvariantsToInvariants`; each step is a short named `have`.  Extracted from
  -- `recLayerHom_eq_zero_iff` (it does not involve the formation module); the remaining
  -- length is the two-sided transport through four identifications, no construction is wrong.
  classical
  let : Module ℤ A.V := A.hV2
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
  set B := Rep.quotientToInvariants A U.toSubgroup with hBdef
  set fEq := fixedInvariantsEquiv A U.toSubgroup with hfEq
  -- Step 2: identify `N_G(C^U) = normSubmodule B` (via `tateH0Norm`) with
  -- `normImage A U` (via `Representation.norm`), transported across the iso.
  -- The abbreviating homs of the norm/domain identifications.
  set ha := (groupHomology.H0Iso B).hom with hha
  set n := TateCohomology.normCoinvariantsToInvariants B with hn
  set hb := (groupCohomology.H0Iso B).inv with hhb
  have hb_inj : Function.Injective hb.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have ha_surj : Function.Surjective ha.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have htate : ∀ z, (TateCohomology.tateH0Norm B).hom z = hb.hom (n.hom (ha.hom z)) := by
    intro z; rfl
  have hisoinv : (cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x = hb.hom (fEq.symm x) :=
    rfl
  -- The kernel-transport equivalence.
  have hker : (cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x
        ∈ ClassFieldTheory.normSubmodule B ↔
      ∃ c, n.hom c = fEq.symm x := by
    rw [ClassFieldTheory.normSubmodule, LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz'⟩
      rw [htate, hisoinv] at hz'
      exact ⟨ha.hom z, hb_inj hz'⟩
    · rintro ⟨c, hc⟩
      obtain ⟨z, rfl⟩ := ha_surj c
      exact ⟨z, by rw [htate, hisoinv, hc]⟩
  -- The concrete-norm description of `range n.hom` (`normCoinvariantsToInvariants`),
  -- mirroring `HerbrandG` but over the quotient `G ⧸ U` acting on `C^U`.
  -- Pin the `Module ℤ`-instances to avoid the `AddCommGroup.toIntModule` diamond.
  let : Module ℤ B.V := B.hV2
  let : Module ℤ (B.ρ.invariants) := B.ρ.invariants.module
  have hcomp : (Rep.coinvariantsMk ℤ (G ⧸ U.toSubgroup)).app B ≫ n ≫
        ModuleCat.ofHom B.ρ.invariants.subtype
      = ModuleCat.ofHom (Representation.norm B.ρ) := by
    ext y; rfl
  have hmkcoe : ∀ y : B.V,
      ((n.hom (((Rep.coinvariantsMk ℤ (G ⧸ U.toSubgroup)).app B).hom y) : B.V))
        = Representation.norm B.ρ y := by
    intro y
    have key := congrArg (fun m => (ModuleCat.Hom.hom m) y) hcomp
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Submodule.coe_subtype] using key
  have hsurj := (ModuleCat.epi_iff_surjective
    ((Rep.coinvariantsMk ℤ (G ⧸ U.toSubgroup)).app B)).1 inferInstance
  have hRN : (∃ c, n.hom c = fEq.symm x) ↔
        ((fEq.symm x : B.ρ.invariants) : B.V) ∈ LinearMap.range (Representation.norm B.ρ) := by
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨y, rfl⟩ := hsurj c
      exact ⟨y, by rw [← hmkcoe y]; exact congrArg Subtype.val hc⟩
    · rintro ⟨y, hy⟩
      exact ⟨((Rep.coinvariantsMk ℤ (G ⧸ U.toSubgroup)).app B).hom y,
        Subtype.ext (by rw [hmkcoe y]; exact hy)⟩
  -- `(x : A) ∈ normImage A U` iff the underlying vector of `fEq.symm x` is a norm.
  have hvcoe : (((fEq.symm x : B.ρ.invariants) : B.V) : A) = (x : A) :=
    fixedInvariantsEquiv_symm_apply_coe_coe A U.toSubgroup x
  have hnormimg : (x : A) ∈ normImage A U ↔
      ((fEq.symm x : B.ρ.invariants) : B.V) ∈ LinearMap.range (Representation.norm B.ρ) := by
    rw [normImage, Submodule.mem_map]
    constructor
    · rintro ⟨v, ⟨y, hy⟩, hvx⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      change ((Representation.norm B.ρ y : B.V) : A) = _
      rw [hvcoe]
      have hyv : (Representation.norm B.ρ y : B.V) = v := hy
      rw [hyv]
      exact hvx
    · rintro ⟨y, hy⟩
      refine ⟨Representation.norm B.ρ y, ⟨y, rfl⟩, ?_⟩
      change ((Representation.norm B.ρ y : B.V) : A) = (x : A)
      rw [hy, hvcoe]
  rw [hker, hRN]
  exact hnormimg.symm

omit [TotallyDisconnectedSpace G] in
/-- **Layer kernel bridge** (`cf:rec`).  An invariant `x ∈ C^G` is killed by the
finite-layer reciprocity map `rec_{G/U}` iff it is a norm from the layer `U`, i.e.
`x ∈ N_{G/U}C^U`.  This is the transport of `ClassFieldTheory.finiteRec_ker`
(`ker rec_{G/U} = N_{G/U}C^U` as a submodule of `H⁰(C^U)`) across the domain
identification `cohH0FixedIsoInvariants` (`H⁰(C^U) ≅ C^G`) and the identification
of the layer norm submodule `normSubmodule (Rep.quotientToInvariants A U)` with `normImage A U`
(both are `N_{G/U}C^U`, the former via `tateH0Norm`, the latter via
`Representation.norm`; bridged by `cohH0FixedIsoInvariants_inv_mem_normSubmodule_iff`). -/
-- blueprint.tex cf:rec / prop:finrec-rec-surj-ker (ker rec_{G/U} = N_{G/U}C^U on C^G)
theorem recLayerHom_eq_zero_iff {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenNormalSubgroup G) (x : classInv A) :
    recLayerHom fm U x = 0 ↔ (x : A) ∈ normImage A U := by
  classical
  let : Module ℤ A.V := A.hV2
  let : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let : DecidableEq (G ⧸ U.toSubgroup) := Classical.decEq _
  set B := Rep.quotientToInvariants A U.toSubgroup with hBdef
  -- Step 1: `recLayerHom fm U x = 0` iff `iso.inv.hom x ∈ N_G(C^U)` (the finite
  -- layer norm submodule of `H⁰(C^U)`), by transporting `ClassFieldTheory.finiteRec_ker`.
  have hz : recLayerHom fm U x = 0 ↔
      (cohH0FixedIsoInvariants A U.toSubgroup).inv.hom x
        ∈ ClassFieldTheory.normSubmodule B := by
    rw [← ClassFieldTheory.finiteRec_ker B
          (fundamentalCocycleLayer fm U.toOpenSubgroup)
          (fixedRep_isClassModule fm U.toOpenSubgroup)
          (fundamentalCocycleLayer_isFundamental fm U.toOpenSubgroup),
        LinearMap.mem_ker]
    simp only [recLayerHom, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
      Function.comp_apply]
    exact Iff.rfl
  rw [hz]
  exact cohH0FixedIsoInvariants_inv_mem_normSubmodule_iff A U x

theorem rec_ker {A : Rep ℤ G} (fm : FormationModule A) (x : classInv A) :
    rec fm x = 0 ↔ (x : A) ∈ universalNorms A := by
  -- Reduce the universal-norms membership to the per-layer norm membership,
  -- then to the per-layer reciprocity-kernel condition via the layer bridge.
  rw [mem_universalNorms]
  have hlayers : (∀ U : OpenNormalSubgroup G, (x : A) ∈ normImage A U)
      ↔ ∀ U : OpenNormalSubgroup G, recLayerHom fm U x = 0 :=
    forall_congr' fun U => (recLayerHom_eq_zero_iff fm U x).symm
  rw [hlayers]
  -- `rec = ρ⁻¹ ∘ recToLimit` with `ρ⁻¹` an isomorphism, so `rec x = 0` iff the
  -- limit assembly vanishes; the limit element vanishes iff every component does.
  have hE : rec fm x = 0 ↔ recToLimit fm x = 0 := by
    rw [rec_apply]
    exact (abelianizedLimitMulEquiv (G := G)).symm.toAdditive.map_eq_zero_iff
  rw [hE]
  rw [show (0 : Additive (ProfiniteGrp.limit (abelianizedDiagram G)))
        = Additive.ofMul 1 from rfl]
  rw [recToLimit_apply]
  rw [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun U => ?_
  exact toMul_eq_one

/-! ## `cf:nakayama-tate-profinite`: profinite Nakayama–Tate duality

For a class formation `(G, C)` with `A` a discrete `G`-module that is finitely
generated and `ℤ`-free, cup product with the fundamental invariant `inv` induces a
**topological isomorphism** `Ĥⁱ(G, Hom(A,C)) ≅ Ĥ^{2-i}(G, A)^∨` for every `i ∈ ℤ`,
where the right-hand side is the Pontryagin dual of the profinite/discrete group
`Ĥ^{2-i}(G, A)`.  Both sides carry the blueprint-convention topology of
`profinite-cohom:topology`(i): the cofiltered-limit profinite topology in degrees
`≤ 0` and the discrete topology in degrees `≥ 1` (assembled in
`NakayamaTateProfiniteTarget.lean`).  The proof — cup with `inv`, using
`cor:profinite-cup-pairing` (`i ≤ 0`), `cor:profinite-cup-pairing-swapped`
(`i ≥ 2`) and the stationary-limit clause (`i = 1`) — is assembled below
(`nakayamaTateProfiniteNonpos` and the positive-degree legs). -/

open ContinuousCohomology in
/-- **The degree-split blueprint topology on `Ĥⁱ(G, Hom(A,C))`** for every `i`
(`cf:nakayama-tate-profinite` / `profinite-cohom:topology`(i)): the cofiltered-limit
profinite topology `homTateTopology` for `i ≤ 0` and the discrete topology
`homTatePosTopology` for `i ≥ 1`.  This packages the two degree branches of
`NakayamaTateProfiniteTarget.lean` into a single `TopologicalSpace` so that
`cf:nakayama-tate-profinite` can be stated uniformly over `i : ℤ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side topology, all degrees)
@[reducible] noncomputable def homTateTopologyAll (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) :
    TopologicalSpace ↥(tateProfinite ((Rep.ihom A).obj C) i) :=
  if hi : i ≤ 0 then homTateTopology A hA fm i hi
  else homTatePosTopology A i (by omega)

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite` (profinite Nakayama–Tate duality, HEADLINE).**
For `G` profinite, `C` a formation module (`FormationModule`), and `A` a discrete
`G`-module that is finitely generated and `ℤ`-free (`Module.Finite ℤ A`,
`Module.Free ℤ A`), cup product with the fundamental invariant `inv` induces, for
every `i : ℤ`, a **topological isomorphism** (a `ContinuousAddEquiv`)
```
  Ĥⁱ(G, Hom(A,C)) ≅ Ĥ^{2-i}(G, A)^∨
```
onto the Pontryagin dual `nakayamaTateProfiniteTarget A i` of `Ĥ^{2-i}(G, A)`.
Both sides carry their blueprint-convention degree-split topologies
(`homTateTopologyAll` on the internal-hom side, `aSideTopology` on the module
side).  The construction of the cup-with-`inv` map and the proof that it is a
topological isomorphism (`cor:profinite-cup-pairing` for `i ≤ 0`,
`cor:profinite-cup-pairing-swapped` for `i ≥ 2`, the stationary-limit clause for
`i = 1`) are assembled from the layer legs (see the three-iso composite in the body). -/
-- blueprint.tex cf:nakayama-tate-profinite (Prop, profinite Nakayama–Tate duality, i ≤ 0)
noncomputable def nakayamaTateProfiniteNonpos (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : i ≤ 0) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) := by
  -- Three-iso composite, mirroring the `H²(G,ℤ)` case
  -- (`hTwoZPontryaginDualIsoAbelianization`): transport the Hom side to the
  -- profinite limit of the finite layers (`e1`), identify that limit with the
  -- limit of the A-side layer Pontryagin duals via the layer Nakayama–Tate
  -- natural iso (`e2`, `class-formations-8-1-1`), then reconcile that limit with
  -- the Pontryagin dual of the degree-`(2-i)` colimit `Ĥ^{2-i}(G, A)^∨`
  -- (`e3.symm`, `class-formations-8-1-2`).
  letI := aSideTopology A (2 - i)
  -- In this regime the Hom-side blueprint topology is the profinite `homTateTopology`.
  rw [show homTateTopologyAll A hA fm i = homTateTopology A hA fm i hi from dite_eq_left hi]
  letI := homTateTopology A hA fm i hi
  haveI : NeZero (2 - i).toNat := neZero_twoSubToNat hi
  -- e1 : `Ĥⁱ(G, Hom(A,C)) ≃ₜ+ Additive (homTateProfiniteGrp)` (faithfulness transport).
  have e1 := homTateContinuousAddEquiv A hA fm i hi
  -- e2 (as a `ContinuousMulEquiv`): limit of the finite layers `≅` limit of the
  -- A-side layer duals, via the whiskered layer Nakayama–Tate natural iso and the
  -- explicit-vs-categorical limit comparison, exactly as
  -- `continuousMulEquivLayerPontryaginDualLimit` in the `H²(G,ℤ)` case.
  -- Re-indexed over the cofinal trivializing subsystem `A^U = A`
  -- (`class-formations-8-1-1-1-2-1-3-1-2-2-1`, `NakayamaTateNonposLimitLeg.lean`),
  -- so this no longer consumes the refuted all-`U` `layerNakayamaTateNatIso`.
  let iso : (homTateProfiniteGrp A hA fm i hi) ≅
      (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat)) :=
    homTateProfiniteGrpCofinalLimitIso A hA fm i hi
  let e2mul : ContinuousMulEquiv (homTateProfiniteGrp A hA fm i hi)
      (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat)) :=
    { CompHausLike.homeoOfIso ((forget₂ ProfiniteGrp Profinite).mapIso iso) with
      map_mul' := map_mul iso.hom.hom }
  have e2 : ContinuousAddEquiv (Additive (homTateProfiniteGrp A hA fm i hi))
      (Additive (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat))) :=
    ContinuousAddEquiv.mk' e2mul.toHomeomorph e2mul.map_mul
  -- e3 : `Ĥ^{2-i}(G, A)^∨ ≃ₜ* limit of the A-side layer duals` (2-i ≥ 2 ≥ 1).
  have e3 := aLayerPontryaginDualEquiv A (2 - i) (by omega)
  have e3add : ContinuousAddEquiv
      (Additive (ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat)))
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) :=
    ContinuousAddEquiv.mk' e3.symm.toHomeomorph e3.symm.map_mul
  exact e1.trans (e2.trans e3add)

/-- Applying a `cast` of a `ContinuousAddEquiv` along a (topological-space)
instance equality of its domain reduces to the underlying application: the
underlying map is independent of the domain topology.  Used to peel the
degree-split `Eq.mpr`/`cast` transport that `rw [dite_eq_left hi]` inserts into
`nakayamaTateProfiniteNonpos` for general `i ≤ 0`. -/
theorem cae_cast_apply {X Y : Type*} [Add X] [Add Y]
    {τ₁ τ₂ : TopologicalSpace X} {σ : TopologicalSpace Y}
    (hτ : τ₁ = τ₂)
    (e : @ContinuousAddEquiv X τ₁ Y σ _ _) (x : X) :
    (cast (congrArg (fun t => @ContinuousAddEquiv X t Y σ _ _) hτ) e) x = e x := by
  subst hτ
  rfl

open ContinuousCohomology in
set_option backward.isDefEq.respectTransparency false in
/-- **The underlying map of `nakayamaTateProfiniteNonpos`** (`i ≤ 0`): the three-leg composite
`e1.trans (e2.trans e3add)`, read through the degree-split `Eq.mpr`/`cast` transport that
`rw [dite_eq_left hi]` inserts into the `def` (peeled by `cae_cast_apply`).  This is the
unfolding point consumers use instead of unfolding the `def`. -/
theorem nakayamaTateProfiniteNonpos_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (v : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    letI := aSideTopology A (2 - i)
    Additive.toMul (nakayamaTateProfiniteNonpos A hA fm i hi v)
      = (aLayerPontryaginDualEquiv A (2 - i) (by omega)).symm
          ((homTateProfiniteGrpCofinalLimitIso A hA fm i hi).hom
            (Additive.toMul ((homTateContinuousAddEquiv A hA fm i hi) v))) := by
  let := aSideTopology A (2 - i)
  have htop : homTateTopologyAll A hA fm i = homTateTopology A hA fm i hi := dite_eq_left hi
  unfold nakayamaTateProfiniteNonpos
  simp only [eq_mpr_eq_cast]
  rw [cae_cast_apply htop.symm]
  rfl

open ContinuousCohomology in
/-- **STEP A of `class-formations-10-1-2` (layer-`U` coordinate of the degree-`i`
profinite Nakayama–Tate iso = per-`U` cofinal component, general `i ≤ 0`).**

For every `i ≤ 0` and an object `V` of the cofinal trivializing subcategory
(`U := (trivializingProperty A).ι.obj V`, so `A^U = A` with `hAU := V.property`),
reading the layer-`U` coordinate of `nakayamaTateProfiniteNonpos A hA fm i hi` — the
domain side by the layer projection `tateProfiniteπ ((Rep.ihom A).obj C) i hi U`, the
A-side codomain by the layer restriction `aLayerPontryaginDualLeg A (2-i) U` (the
`U`-leg of `aLayerPontryaginDualEquiv A (2-i)`) — recovers exactly the per-`U`
cofinal degree-`i` layer Nakayama–Tate component
`cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi U hAU`.

The proof composes the three cone-leg laws of the composite
`nakayamaTateProfiniteNonpos = e1.trans (e2.trans e3add)`:
* `e3add` (`aLayerPontryaginDualLeg_symm_apply`): the `symm` of the A-side dual
  comparison reads the layer via `aLayerPontryaginDualLeg`;
* `e2` (`val_homTateProfiniteGrpCofinalLimitIso_hom`): the cofinal limit iso's
  `U`-leg is the object component `cofinalNonposLayerIsoComponent … V`;
* `e1` (`limitπ_homTateContinuousAddEquiv`): the Hom-side faithfulness transport's
  `U`-leg is `tateProfiniteπ`.
The `Multiplicative`/`FiniteGrp` packaging of the object component is defeq to the
underlying equiv, closing by `rfl`.  The degree-split `Eq.mpr`
(`rw [show homTateTopologyAll … = homTateTopology … from dite_eq_left hi]`) inside
`nakayamaTateProfiniteNonpos` for general `i` leaves the underlying element
unchanged, so `hx` still holds by `rfl` (the general `i ≤ 0` extension of the
`i = 0` STEP A, `dual-4-3-1-2`); no new axioms. -/
-- blueprint.tex cf:nakayama-tate-profinite (STEP A: layer-U coordinate = cofinal component, i ≤ 0)
theorem aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory)
    (v : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    letI := aSideTopology A (2 - i)
    aLayerPontryaginDualLeg A (2 - i) (by omega) ((trivializingProperty A).ι.obj V)
        (Additive.toMul (nakayamaTateProfiniteNonpos A hA fm i hi v))
      = cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi
          V.obj V.property
          (tateProfiniteπ ((Rep.ihom A).obj C) i hi
            ((trivializingProperty A).ι.obj V) v) := by
  let := aSideTopology A (2 - i)
  -- `nakayamaTateProfiniteNonpos = e1.trans (e2.trans e3add)`, but for general `i`
  -- the degree-split `rw [dite_eq_left hi]` inside the `def` leaves an `Eq.mpr`/`cast`
  -- transport along the (propositional) topology equality `homTateTopologyAll =
  -- homTateTopology`.  Peel that cast with `cae_cast_apply`; the remaining
  -- underlying element is then defeq to the composite (`rfl`, as at `i = 0`).
  rw [nakayamaTateProfiniteNonpos_apply]
  -- e3add cone leg (symm form).
  rw [aLayerPontryaginDualLeg_symm_apply A (2 - i) (by omega)]
  -- e2 cone leg (cofinal limit iso `U`-leg = object component).
  rw [val_homTateProfiniteGrpCofinalLimitIso_hom A hA fm i hi V]
  -- e1 cone leg (domain projection); `congrArg` dodges the `rw` motive over the
  -- `homTateProfiniteGrp`/`limit (L ⋙ forget₂)` defeq junction.
  refine Eq.trans (congrArg
    (fun t => (forget₂ FiniteGrp ProfiniteGrp).map
        (cofinalNonposLayerIsoComponent A hA fm i hi V).hom t)
    (limitπ_homTateContinuousAddEquiv A hA fm i hi
      ((trivializingProperty A).ι.obj V) v)) ?_
  -- `forget₂`-map of the `FiniteGrp` object component = the underlying equiv.
  exact forget₂_map_cofinalNonposLayerIsoComponent_hom_apply A hA fm i hi V _

open ContinuousCohomology in
/-- Contravariant congruence of `Additive (PontryaginDual (Multiplicative ·))`
along an additive isomorphism `e : X ≃+ Y` of discrete groups.  Both groups carry
the discrete topology, so the functorial `PontryaginDual.map`s of the bundled
continuous characters (`multiplicativeCtsHom`) are continuous for free and
package into an `AddEquiv`.  Because `PontryaginDual` is contravariant, `e : X ≃+ Y`
induces `Additive (PontryaginDual (Multiplicative Y)) ≃+
Additive (PontryaginDual (Multiplicative X))`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; PontryaginDual-functorial transport)
noncomputable def addPontryaginDualCongr {X Y : Type}
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] (e : X ≃+ Y) :
    Additive (PontryaginDual (Multiplicative Y)) ≃+
      Additive (PontryaginDual (Multiplicative X)) :=
  MulEquiv.toAdditive
    { toFun := PontryaginDual.map (multiplicativeCtsHom e.toAddMonoidHom)
      invFun := PontryaginDual.map (multiplicativeCtsHom e.symm.toAddMonoidHom)
      left_inv := fun a => PontryaginDual.ext fun y => by
        simp only [PontryaginDual.map_apply]
        congr 1
        change (AddMonoidHom.toMultiplicative e.toAddMonoidHom)
            ((AddMonoidHom.toMultiplicative e.symm.toAddMonoidHom) y) = y
        simp
      right_inv := fun b => PontryaginDual.ext fun x => by
        simp only [PontryaginDual.map_apply]
        congr 1
        change (AddMonoidHom.toMultiplicative e.symm.toAddMonoidHom)
            ((AddMonoidHom.toMultiplicative e.toAddMonoidHom) x) = x
        simp
      map_mul' := map_mul _ }

open ContinuousCohomology in
/-- **The `i = 1` stationary layer** (`cf:nakayama-tate-profinite`, `i = 1`).  A chosen open
normal subgroup `U₀ ⊴ G` acting trivially on the finitely generated discrete module `A`
(`exists_openNormal_isFixedBy`); `nakayamaTateProfiniteOneAddEquiv` is assembled at this layer,
and consumers reading that equivalence back through a finite layer use the same choice. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; trivial-action stationary layer)
noncomputable def nakayamaTateOneLayer (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A) :
    OpenNormalSubgroup G :=
  (exists_openNormal_isFixedBy A hA (by
    convert (inferInstance : Module.Finite ℤ A) using 2
    exact Subsingleton.elim _ _)).choose

open ContinuousCohomology in
/-- The stationary layer `nakayamaTateOneLayer A hA` acts trivially on `A`. -/
theorem nakayamaTateOneLayer_triv (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A) :
    ∀ (u : (nakayamaTateOneLayer A hA : Subgroup G)) (a : A), A.ρ (u : G) a = a := by
  rw [nakayamaTateOneLayer]
  exact fun u a => (exists_openNormal_isFixedBy A hA (by
    convert (inferInstance : Module.Finite ℤ A) using 2
    exact Subsingleton.elim _ _)).choose_spec a (u : G) u.property

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite`, degree `i = 1` (underlying `AddEquiv`).**
The algebraic core of the `i = 1` stationary-limit clause: the plain additive
isomorphism `Ĥ¹(G, Hom(A,C)) ≃+ Ĥ¹(G, A)^∨` (before recording that both sides
carry the discrete topology).  Assembled by the blueprint stationary-limit
argument as `(a) ≫ (c) ≫ PontryaginDual((b).symm)` at a trivial-action open
normal `U₀`:

* (a) [`class-formations-8-2-1`] Hom-side colimit is stationary from `U₀`;
* (b) [`class-formations-8-2-2`] `A`-side colimit is stationary from `U₀`;
* (c) [`class-formations-8-2-3`] finite-layer Tate–Nakayama at `U₀`.

The assembly of these three legs into this `≃+` is `class-formations-8-2-4`.

RE-INDEX NOTE (`class-formations-8-1-1-1-2-1-3-1-2-3`).  Unlike the `i ≤ 0` and
`i ≥ 2` regimes — which were re-indexed to the cofinal trivializing subsystem
`A^U = A` because the all-`U` layer natural isos `layerNakayamaTateNatIso` /
`layerNakayamaTatePosNatIso` are false off that subsystem — the `i = 1`
stationary legs need **no** re-index.  They obtain their cofinality directly from
`Functor.Final.colimitIso (layerInfResIndex U₀).ι` over the `V ≤ U₀` trivial-
action subcategory (`homStationaryLegAddEquiv`, `aSideStationaryLegOne`), and
consume NEITHER `layerNakayamaTateNatIso` NOR `layerNakayamaTatePosNatIso` (nor
the refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`).  So per the
deliverable clause they are left as-is. -/
-- blueprint.tex cf:nakayama-tate-profinite (Prop, i = 1; underlying additive iso)
noncomputable def nakayamaTateProfiniteOneAddEquiv (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) :
    letI := aSideTopology A (2 - 1)
    ↥(tateProfinite ((Rep.ihom A).obj C) 1) ≃+
      Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - 1)))) :=
  letI := aSideTopology A (2 - 1)
  -- The module side carries the discrete topology (`aSideTopology A 1 = ⊥`); the finite layer
  -- `H¹(G ⧸ U₀, A^{U₀})` is given the discrete topology `⊥`.
  letI : TopologicalSpace ↥(groupCohomology
      (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⊥
  haveI : DiscreteTopology ↥(groupCohomology
      (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⟨rfl⟩
  haveI : DiscreteTopology ↥(tateProfinite A (2 - 1)) := ⟨dite_eq_right (by norm_num)⟩
  -- Assemble `(a) ≫ (c) ≫ PontryaginDual/Additive-functorial image of (b)` at the trivial-action
  -- layer `U₀ = nakayamaTateOneLayer A hA`: (a) the Hom-side stationary colimit, (c) the
  -- finite-layer Tate–Nakayama, (b) the A-side stationary colimit read at `2 - 1 = 1`.
  (homStationaryLegAddEquiv A hA fm (nakayamaTateOneLayer A hA)
      (nakayamaTateOneLayer_triv A hA)).trans
    ((finiteLayerDegOneTNPontryagin A fm (nakayamaTateOneLayer A hA)
      (nakayamaTateOneLayer_triv A hA)).trans
      (addPontryaginDualCongr
        (show ↥(tateProfinite A (2 - 1)) ≃+ ↥(groupCohomology
            (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) from
          aSideStationaryLegOne A (nakayamaTateOneLayer A hA) (nakayamaTateOneLayer_triv A hA))))

open ContinuousCohomology in
/-- **Evaluation of `nakayamaTateProfiniteOneAddEquiv`** at the stationary layer
`U₀ = nakayamaTateOneLayer A hA`: the Hom-side stationary leg, then the finite-layer
Tate–Nakayama equivalence, then the Pontryagin-dual transport of the A-side stationary leg. -/
theorem nakayamaTateProfiniteOneAddEquiv_apply (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C)
    (x : ↥(tateProfinite ((Rep.ihom A).obj C) 1)) :
    letI := aSideTopology A (2 - 1)
    letI : TopologicalSpace ↥(groupCohomology
        (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⊥
    haveI : DiscreteTopology ↥(groupCohomology
        (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) := ⟨rfl⟩
    haveI : DiscreteTopology ↥(tateProfinite A (2 - 1)) := ⟨dite_eq_right (by norm_num)⟩
    nakayamaTateProfiniteOneAddEquiv A hA fm x
      = addPontryaginDualCongr
          (show ↥(tateProfinite A (2 - 1)) ≃+ ↥(groupCohomology
              (Rep.quotientToInvariants A (nakayamaTateOneLayer A hA : Subgroup G)) 1) from
            aSideStationaryLegOne A (nakayamaTateOneLayer A hA) (nakayamaTateOneLayer_triv A hA))
          (finiteLayerDegOneTNPontryagin A fm (nakayamaTateOneLayer A hA)
            (nakayamaTateOneLayer_triv A hA)
            (homStationaryLegAddEquiv A hA fm (nakayamaTateOneLayer A hA)
              (nakayamaTateOneLayer_triv A hA) x)) := by
  rw [nakayamaTateProfiniteOneAddEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply]

open ContinuousCohomology in
/-- **Finiteness of `Ĥ¹(G, A)`** for a finitely generated `ℤ`-free discrete
`G`-module `A` (`cf:nakayama-tate-profinite`, `i = 1` stationary layer).  The
degree-1 profinite Tate group is the inflation colimit `H¹(G, A)`, which is
stationary from any open normal `U₀` acting trivially on `A`
(`class-formations-8-2-2`), i.e. `≅ H¹(G ⧸ U₀, A^{U₀})` — the ordinary
cohomology of the *finite* group `G ⧸ U₀` with finitely generated coefficients,
hence finite.  This finiteness is exactly what collapses the Pontryagin-dual
codomain to the discrete topology in the `ContinuousAddEquiv` of
`nakayamaTateProfiniteOne`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; A-side degree-1 group is finite)
theorem finite_tateProfiniteOne (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) :
    Finite ↥(tateProfinite A 1) := by
  classical
  -- Pick an open normal `U₀` acting trivially on the f.g. discrete module `A`
  -- (`exists_openNormal_isFixedBy`); it is the stationary layer for `Ĥ¹(G, A)`.
  obtain ⟨U₀, hU₀⟩ := exists_openNormal_isFixedBy A hA (by
    convert (inferInstance : Module.Finite ℤ A) using 2
    exact Subsingleton.elim _ _)
  have htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a :=
    fun u a => hU₀ a u u.property
  let : (U₀ : Subgroup G).Normal := U₀.isNormal'
  -- The quotient `G ⧸ U₀` is finite (open subgroup of a profinite group).
  have : Finite (G ⧸ (U₀ : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U₀ : Subgroup G) U₀.isOpen
  let : Fintype (G ⧸ (U₀ : Subgroup G)) := Fintype.ofFinite _
  -- `A^{U₀} = Rep.quotientToInvariants A U₀` is finitely generated over `ℤ` (submodule of the f.g.
  -- `A` over the Noetherian ring `ℤ`); same diamond bridge as `finite_homFixedLayer`.
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp (U₀ : Subgroup G).subtype))
  have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U₀ : Subgroup G).subtype))).mpr hFG using 2
    first | exact Subsingleton.elim _ _
  -- The finite layer `H¹(G ⧸ U₀, A^{U₀})` is finite: it is the ordinary group
  -- cohomology of the *finite* group `G ⧸ U₀` with f.g. coefficients, obtained
  -- from Tate cohomology `Ĥ¹` (finite by `finite_tateCohomology`) across the
  -- `Ĥ¹ ≅ H¹` identification (`tateCohomologyIsoGroupCohomology`).
  have hfinTate : Finite (tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) (1 : ℤ)) :=
    TateCohomology.finite_tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1
  have hfinH : Finite (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    Finite.of_equiv _
      (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toEquiv
  -- Transport finiteness back across the A-side degree-1 stationary leg
  -- `tateProfinite A 1 ≃+ (finiteLayerSystem A 1).obj (op U₀)` (`class-formations-8-2-2-2`).
  exact Finite.of_equiv _ (aSideStationaryLegOne A U₀ htriv).symm.toEquiv

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite`, degree `i = 1` (stationary-limit clause).**
The `i = 1` case of the profinite Nakayama–Tate duality.  Here
`profinite-cohom:topology` gives the *discrete* topology on both sides — the
Hom-side domain carries `homTatePosTopology = ⊥`, and the module-side
`aSideTopology A 1 = ⊥`, so the Pontryagin-dual codomain is the dual of a
*finite* discrete group (`finite_tateProfiniteOne`), hence itself discrete
(`instDiscreteTopologyPontryaginDual` for `CompactSpace`).  A `ContinuousAddEquiv`
between two discrete groups is therefore just an `AddEquiv`
(`nakayamaTateProfiniteOneAddEquiv`) with both continuities free
(`continuous_of_discreteTopology`).  See `nakayamaTateProfinite`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Prop, profinite Nakayama–Tate duality, i = 1)
noncomputable def nakayamaTateProfiniteOne (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : i = 1) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) := by
  subst hi
  letI := homTateTopologyAll A hA fm 1
  letI := aSideTopology A (2 - 1)
  -- Both blueprint topologies collapse to the discrete topology at `i = 1`
  -- (`profinite-cohom:topology`(i)): domain via `homTatePosTopology = ⊥`,
  -- codomain because it is the Pontryagin dual of a *finite* discrete group.
  haveI hdomDisc : @DiscreteTopology _ (homTateTopologyAll A hA fm 1) :=
    ⟨dite_eq_right (by norm_num)⟩
  haveI hAfin : Finite ↥(tateProfinite A (2 - 1)) := by
    rw [show (2 - 1 : ℤ) = 1 from by norm_num]; exact finite_tateProfiniteOne A hA
  haveI hMulDisc : @DiscreteTopology _ (aSideTopology A (2 - 1)) :=
    ⟨dite_eq_right (by norm_num)⟩
  haveI : CompactSpace (Multiplicative ↥(tateProfinite A (2 - 1))) := Finite.compactSpace
  -- `PontryaginDual` of a compact group is discrete; `Additive` inherits it.
  haveI : DiscreteTopology
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - 1))))) := inferInstance
  exact
    { nakayamaTateProfiniteOneAddEquiv A hA fm with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

open ContinuousCohomology in
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, colimit/Nakayama–Tate leg)
/-- **`cf:nakayama-tate-profinite`, `i ≥ 2` — colimit/Nakayama–Tate leg.**
Identifies the internal-hom Tate group `Ĥⁱ(G, Hom(A,C))` with the filtered
colimit of the A-side layer duals `colim_U (Ĥ^{2-i}(G/U, A^U))ᵛ`.

Assembled from `tateProfinite_of_pos` (`Ĥⁱ(G, Hom(A,C)) = colim_U Ĥⁱ(G/U,
Hom(A,C)^U)` for `i ≥ 1`, `profinite-cohom:colim`) and the layer Nakayama–Tate
natural isomorphism `layerNakayamaTatePosNatIso` (`class-formations-8-3-1-1`)
pushed through the filtered colimit (`HasColimit.isoOfNatIso`), reconciled across
the `ModuleCat ℤ` / `FiniteGrp` / `AddCommGrp` and additive/multiplicative
bridges so the A-side lands on `colimit (layerPontryaginDualFunctor A (2 - i) _)`.
This is the *Nakayama–Tate layer-duality* leg of the `i ≥ 2` iso; the remaining
dual-of-limit (`e3`) reconciliation is done in `nakayamaTateProfinitePosAddEquiv`
via `tateProfiniteLayerPontryaginDualEquiv` (`class-formations-8-3-1-2`).  Assembled
(`class-formations-8-3-1-3`) as `nakayamaTatePosColimitLeg`
(`CFT/ClassFormations/NakayamaTatePosColimitLeg.lean`), the composite of the
Hom-side colimit identification (`e1`, `homTatePosColimitEquiv`,
`tateProfinite_of_pos`) with the layer Nakayama–Tate colimit reconciliation
(`e2`, `homLayerColimitDualEquiv`, `NakayamaTatePosColimitLeg.lean`). -/
noncomputable def nakayamaTateProfinitePosColimitAddEquiv (A : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G}
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite ((Rep.ihom A).obj C) i) ≃+
      ↥(colimit (layerPontryaginDualFunctor A (2 - i) (by omega))) :=
  nakayamaTatePosColimitLeg A hA fm i hi

open ContinuousCohomology in
/-- `nakayamaTateProfinitePosColimitAddEquiv` is the colimit leg `nakayamaTatePosColimitLeg`. -/
theorem nakayamaTateProfinitePosColimitAddEquiv_apply (A : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G}
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i) (x : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    nakayamaTateProfinitePosColimitAddEquiv A hA fm i hi x
      = nakayamaTatePosColimitLeg A hA fm i hi x :=
  rfl

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite`, degrees `i ≥ 2` — underlying additive iso.**
The purely algebraic content of the swapped-pairing clause: cup with the
fundamental invariant `inv` induces the *additive* isomorphism
`Ĥⁱ(G, Hom(A,C)) ≃+ Ĥ^{2-i}(G, A)^∨` for `2 ≤ i`.  Built from the swapped
profinite cup pairing `cor:profinite-cup-pairing-swapped` (`profiniteCupSwapped`,
negative Tate factor second) and the finite-layer Tate–Nakayama isos
`tn:nakayama-tate` assembled through `profinite-cup:deflation-cup`.  The topology
enters only through the `PontryaginDual` codomain (`aSideTopology`); the
continuity refinement to a `ContinuousAddEquiv` is handled by
`nakayamaTateProfinitePos`.

Assembled as the composite of the Nakayama–Tate layer-duality colimit leg
`nakayamaTateProfinitePosColimitAddEquiv` (`class-formations-8-3-1-3`) with the
dual-of-limit reconciliation `tateProfiniteLayerPontryaginDualEquiv`
(`class-formations-8-3-1-2`, used via `.symm`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, underlying ≃+)
noncomputable def nakayamaTateProfinitePosAddEquiv (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : 2 ≤ i) :
    letI := aSideTopology A (2 - i)
    ↥(tateProfinite ((Rep.ihom A).obj C) i) ≃+
      Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i)))) := by
  letI := aSideTopology A (2 - i)
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  letI : TopologicalSpace
      (Multiplicative ↥(colimit (layerPontryaginDualFunctor A (2 - i) hj))) := ⊥
  -- The Nakayama–Tate layer-duality leg identifies the Hom-side Tate group with
  -- the filtered colimit of the A-side layer duals.
  refine (nakayamaTateProfinitePosColimitAddEquiv A hA fm i hi).trans ?_
  -- `e3` (`class-formations-8-3-1-2`): the Pontryagin dual of the compact
  -- degree-`(2 - i)` Tate limit is the filtered colimit of the layer duals; used
  -- via `.symm` and reinterpreted additively (`MulEquiv.toAdditiveRight`).
  exact MulEquiv.toAdditiveRight
    (tateProfiniteLayerPontryaginDualEquiv A (2 - i) hj).symm.toMulEquiv

open ContinuousCohomology in
/-- **Value of `nakayamaTateProfinitePosAddEquiv`**: the colimit leg followed by the inverse
dual-of-limit reconciliation `tateProfiniteLayerPontryaginDualEquiv.symm`.  The API consumers
use instead of unfolding the composite. -/
theorem nakayamaTateProfinitePosAddEquiv_apply (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0) (x : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    letI := aSideTopology A (2 - i)
    letI : TopologicalSpace
        (Multiplicative ↥(colimit (layerPontryaginDualFunctor A (2 - i) hj))) := ⊥
    Additive.toMul (nakayamaTateProfinitePosAddEquiv A hA fm i hi x)
      = (tateProfiniteLayerPontryaginDualEquiv A (2 - i) hj).symm
          (Multiplicative.ofAdd (nakayamaTateProfinitePosColimitAddEquiv A hA fm i hi x)) :=
  rfl

open ContinuousCohomology in
omit [TotallyDisconnectedSpace G] in
/-- **The Pontryagin-dual target is discrete for `i ≥ 2`.**
For `2 ≤ i` the module-side degree `2 - i ≤ 0`, so `Ĥ^{2-i}(G, A)` carries the
*profinite* (compact) topology `aSideTopology`; the Pontryagin dual of a compact
abelian group is discrete, hence
`Additive (PontryaginDual (Multiplicative ↥(Ĥ^{2-i}(G, A))))` is discrete.  This
is what lets the underlying `≃+` (`nakayamaTateProfinitePosAddEquiv`) be upgraded
to a topological isomorphism: both sides are discrete (the internal-hom side is
discrete by `profinite-cohom:topology`(i) since `i ≥ 1`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, Pontryagin dual of profinite is discrete)
theorem discreteTopology_nakayamaTateProfinitePosTarget (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hi : 2 ≤ i) :
    letI := aSideTopology A (2 - i)
    DiscreteTopology
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) := by
  -- For `2 ≤ i` the module-side degree `2 - i ≤ 0`, so `aSideTopology` is the profinite
  -- (compact, Hausdorff) topology `aSideTopologyNonpos` — in particular `Ĥ^{2-i}(G,A)` is compact.
  have hj : (2 - i : ℤ) ≤ 0 := by omega
  let := aSideTopology A (2 - i)
  have hc : @CompactSpace ↥(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
    rw [show aSideTopology A (2 - i) = aSideTopologyNonpos A (2 - i) hj from dite_eq_left hj]
    exact compactSpace_aSide A (2 - i) hj
  -- `Multiplicative` inherits compactness, and the Pontryagin dual of a *compact* abelian group
  -- is discrete (Mathlib `PontryaginDual.instDiscreteTopology` for `[CompactSpace A]`); `Additive`
  -- then inherits the discrete topology.
  infer_instance

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite`, degrees `i ≥ 2` (swapped-pairing clause).**
The `i ≥ 2` case of the profinite Nakayama–Tate duality, established via
`cor:profinite-cup-pairing-swapped` (`profiniteCupSwapped`), placing the negative
Tate factor second.  See `nakayamaTateProfinite`.

The topological isomorphism is assembled from its underlying additive iso
`nakayamaTateProfinitePosAddEquiv` by noting that **both** sides are discrete:
the internal-hom side `Ĥⁱ(G, Hom(A,C))` carries the positive-degree discrete
topology `profinite-cohom:topology`(i) (here `i ≥ 1`, so `homTateTopologyAll`
reduces to `⊥`), and the target `Ĥ^{2-i}(G, A)^∨` is discrete because it is the
Pontryagin dual of the compact group `Ĥ^{2-i}(G, A)` (`2 - i ≤ 0`),
`discreteTopology_nakayamaTateProfinitePosTarget`.  A group isomorphism between
discrete spaces is automatically continuous both ways. -/
-- blueprint.tex cf:nakayama-tate-profinite (Prop, profinite Nakayama–Tate duality, i ≥ 2)
noncomputable def nakayamaTateProfinitePos (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : 2 ≤ i) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) := by
  letI := homTateTopologyAll A hA fm i
  letI := aSideTopology A (2 - i)
  -- The internal-hom side is discrete: `homTateTopologyAll` reduces to `⊥` for `i ≥ 1`.
  haveI hdom : @DiscreteTopology ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (homTateTopologyAll A hA fm i) := by
    have h : homTateTopologyAll A hA fm i = homTatePosTopology A i (by omega) :=
      dite_eq_right (by omega)
    rw [h]
    exact discreteTopology_tateProfinitePos (by omega)
  -- The Pontryagin-dual target is discrete (dual of the compact group `Ĥ^{2-i}(G,A)`).
  haveI hdual := discreteTopology_nakayamaTateProfinitePosTarget A i hi
  -- A group iso between discrete spaces is a topological iso (continuous both ways).
  let e := nakayamaTateProfinitePosAddEquiv A hA fm i hi
  exact ContinuousAddEquiv.mk'
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    e.map_add

open ContinuousCohomology in
/-- **Value of `nakayamaTateProfinitePos`**: its underlying function is that of the additive
iso `nakayamaTateProfinitePosAddEquiv`.  The API consumers use instead of unfolding. -/
theorem nakayamaTateProfinitePos_apply (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ)
    (hi : 2 ≤ i) (x : ↥(tateProfinite ((Rep.ihom A).obj C) i)) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    nakayamaTateProfinitePos A hA fm i hi x = nakayamaTateProfinitePosAddEquiv A hA fm i hi x :=
  rfl

open ContinuousCohomology in
/-- **`cf:nakayama-tate-profinite` (profinite Nakayama–Tate duality, HEADLINE).**
Assembled from the three blueprint degree regimes by the trichotomy on `i`:
`nakayamaTateProfiniteNonpos` (`i ≤ 0`, `cor:profinite-cup-pairing`),
`nakayamaTateProfiniteOne` (`i = 1`, stationary-limit clause) and
`nakayamaTateProfinitePos` (`i ≥ 2`, `cor:profinite-cup-pairing-swapped`).  For
`G` profinite, `C` a formation module (`FormationModule`), and `A` a discrete
`G`-module that is finitely generated and `ℤ`-free (`Module.Finite ℤ A`,
`Module.Free ℤ A`), cup product with the fundamental invariant `inv` induces, for
every `i : ℤ`, a **topological isomorphism** (a `ContinuousAddEquiv`)
```
  Ĥⁱ(G, Hom(A,C)) ≅ Ĥ^{2-i}(G, A)^∨
```
onto the Pontryagin dual `nakayamaTateProfiniteTarget A i` of `Ĥ^{2-i}(G, A)`.
Both sides carry their blueprint-convention degree-split topologies
(`homTateTopologyAll` on the internal-hom side, `aSideTopology` on the module
side). -/
-- blueprint.tex cf:nakayama-tate-profinite (Prop, profinite Nakayama–Tate duality)
noncomputable def nakayamaTateProfinite (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) :
    letI := homTateTopologyAll A hA fm i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv ↥(tateProfinite ((Rep.ihom A).obj C) i)
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))) :=
  if h0 : i ≤ 0 then nakayamaTateProfiniteNonpos A hA fm i h0
  else if h1 : i = 1 then nakayamaTateProfiniteOne A hA fm i h1
  else nakayamaTateProfinitePos A hA fm i (by omega)

/-! ## `cf:rec-agrees-nakayama`: the degree-0 duality map equals `rec`

The blueprint's degree-0 profinite Tate–Nakayama duality map
`Φ : C^G ↠ Θ⁰(G,C) ≃ Gᵃᵇ` is the composite of

* the surjection `C^G ↠ Θ⁰(G,C)` (`cf:universal-norms-lc`: `tateZeroDiagLinear`
  onto the concrete limit `tateZeroLimitSub C ≅ Θ⁰(G,C) = tateProfinite C 0` via
  `tateProfiniteZeroInvLimIso`, surjective for level-compact `C` by
  `universalNorms_limit_surjective`/`tateZero_iso_quot`);
* the coefficient bridge `Θ⁰(G,C) ≅ Θ⁰(G, Hom(ℤ,C))` (`Hom(ℤ,C) ≅ C`,
  `ihomTrivialObjIso`, transported by coefficient functoriality of
  `tateProfinite`, `tateProfiniteMapIso`);
* the degree-0 profinite Nakayama–Tate duality iso at `A = ℤ`, `i = 0`
  (`cf:nakayama-tate-profinite`, `nakayamaTateProfinite`), landing in
  `Θ²(G,ℤ)^∨`;
* the profinite `foundations:H-2-ab` identification `Θ²(G,ℤ)^∨ ≅ Gᵃᵇ`
  (`hTwoZPontryaginDualIsoAbelianization`).

`cf:rec-agrees-nakayama` asserts this map `Φ` **equals** the assembled reciprocity
homomorphism `rec` of `cf:rec`.  The proof (compatibility along the finite layers,
`prop:profinite-cup-deflation-cup`, `def:finrec-rec`) is deferred to
`class-formations-10`. -/

open ContinuousCohomology in
/-- **Coefficient functoriality of the profinite Tate object, as an iso.**  A
morphism-of-coefficients iso `e : A ≅ B` of discrete `G`-modules induces
`Ĥⁱ(G,A) ≅ Ĥⁱ(G,B)` (`profinite-cohom:tate-profinite`, `tateProfiniteMap` with
the functor laws `tateProfiniteMap_comp`/`tateProfiniteMap_id`). -/
-- blueprint.tex profinite-cohom:tate-profinite (coefficient iso `Ĥⁱ(G,e)`)
@[implicit_reducible] noncomputable def tateProfiniteMapIso {A B : Rep ℤ G} (e : A ≅ B) (i : ℤ) :
    tateProfinite A i ≅ tateProfinite B i where
  hom := tateProfiniteMap A B e.hom i
  inv := tateProfiniteMap B A e.inv i
  hom_inv_id := by
    rw [← tateProfiniteMap_comp, e.hom_inv_id, tateProfiniteMap_id]
  inv_hom_id := by
    rw [← tateProfiniteMap_comp, e.inv_hom_id, tateProfiniteMap_id]

/-- **The coefficient bridge `Hom(ℤ,C) ≅ C`.**  The internal hom out of the
tensor unit `ℤ = 𝟙_(Rep ℤ G)` is the identity functor, via
`MonoidalClosed.unitNatIso`.  This is the canonical identification the blueprint
uses to read `cf:nakayama-tate-profinite` at `A = ℤ` as a statement about
`Θ⁰(G,C)`. -/
-- blueprint.tex cf:rec-agrees-nakayama (`Hom(ℤ,C) ≅ C`)
@[implicit_reducible] noncomputable def ihomTrivialObjIso (C : Rep ℤ G) :
    (Rep.ihom (Rep.trivial ℤ G ℤ)).obj C ≅ C :=
  (MonoidalClosed.unitNatIso (C := Rep ℤ G)).symm.app C

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The tensor unit `ℤ = 𝟙_(Rep ℤ G)` is a discrete `G`-module: the trivial
action fixes everything, so every stabiliser is `univ`, hence open. -/
-- blueprint.tex cf:rec-agrees-nakayama (`ℤ` discrete, for `nakayamaTateProfinite` at `A = ℤ`)
theorem isDiscrete_trivialZ : ContinuousCohomology.IsDiscrete (Rep.trivial ℤ G ℤ) := by
  intro a
  have hset : {g : G | (Rep.trivial ℤ G ℤ).ρ g a = a} = Set.univ := by
    ext g; simp
  rw [hset]; exact isOpen_univ

open ContinuousCohomology in
/-- **The degree-0 profinite Tate–Nakayama duality map** `Φ : C^G → Gᵃᵇ`
(`cf:rec-agrees-nakayama`).  The composite `C^G ↠ Θ⁰(G,C) ≃ Θ⁰(G,Hom(ℤ,C)) ≃
Θ²(G,ℤ)^∨ ≃ Gᵃᵇ` described above, written additively to match `rec`. -/
-- blueprint.tex cf:rec-agrees-nakayama (the map `Φ : C^G ↠ Θ⁰(G,C) ≃ Gᵃᵇ`)
@[implicit_reducible]
noncomputable def recNakayamaMap {C : Rep ℤ G} (fm : FormationModule C) :
    classInv C →+ Additive (ContinuousCohomology.profiniteAbelianization G) :=
  letI := homTateTopologyAll (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0
  letI := aSideTopology (Rep.trivial ℤ G ℤ) (2 - 0)
  letI := hTwoProfiniteZTopology G
  -- `C^G ↠ Θ⁰(G,C)`: diagonal into the concrete limit, then `tateProfinite C 0`.
  let proj : classInv C →+ ↥(tateProfinite C 0) :=
    ((tateProfiniteZeroInvLimIso C).inv.hom.toAddMonoidHom).comp
      (tateZeroDiagLinear C).toAddMonoidHom
  -- `Θ⁰(G,C) ≅ Θ⁰(G,Hom(ℤ,C))` (coefficient bridge `Hom(ℤ,C) ≅ C`).
  let bridge : ↥(tateProfinite C 0) →+
      ↥(tateProfinite ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) 0) :=
    (tateProfiniteMapIso (ihomTrivialObjIso C).symm 0).hom.hom.toAddMonoidHom
  -- `cf:nakayama-tate-profinite` at `A = ℤ`, `i = 0`: `Θ⁰(G,Hom(ℤ,C)) ≃ Θ²(G,ℤ)^∨`.
  let nak : ↥(tateProfinite ((Rep.ihom (Rep.trivial ℤ G ℤ)).obj C) 0) →+
      Additive (PontryaginDual (Multiplicative ↥(tateProfinite (Rep.trivial ℤ G ℤ) (2 - 0)))) :=
    (nakayamaTateProfinite (Rep.trivial ℤ G ℤ) isDiscrete_trivialZ fm 0).toAddEquiv.toAddMonoidHom
  -- `foundations:H-2-ab`: `Θ²(G,ℤ)^∨ ≅ Gᵃᵇ`.
  let hab : Additive (PontryaginDual (Multiplicative ↥(hTwoProfiniteZ G))) →+
      Additive (ContinuousCohomology.profiniteAbelianization G) :=
    (hTwoZPontryaginDualIsoAbelianization G).toMulEquiv.toAdditive.toAddMonoidHom
  hab.comp (nak.comp (bridge.comp proj))

open ContinuousCohomology in
/-- **Layer coordinate of `rec`.**  The `U`-component of the cone map
`toAbelianizedLimit` applied to `rec fm x = varprojlim_U rec_{G/U}` is, by
construction of `recToLimit`/`rec`, exactly the finite-layer reciprocity map
`rec_{G/U} x = recLayerHom fm U x`.  This is the projection half of the universal
property `Gᵃᵇ ≅ varprojlim_U (G/U)ᵃᵇ`. -/
-- blueprint.tex cf:rec (`proj_U ∘ rec = rec_{G/U}`)
theorem abelianizedProj_recMul {C : Rep ℤ G} (fm : FormationModule C)
    (U : OpenNormalSubgroup G) (x : classInv C) :
    abelianizedProj G U (recMul fm x) = Additive.toMul (recLayerHom fm U x) := by
  -- `recMul fm x = abelianizedLimitMulEquiv.symm (toMul (recToLimit fm x))`, so
  -- applying the cone map (`= abelianizedLimitMulEquiv`) returns `recToLimit`.
  rw [← toAbelianizedLimit_val_apply, toAbelianizedLimit_recMul, recToLimit_apply_val]

end ClassFieldTheory
