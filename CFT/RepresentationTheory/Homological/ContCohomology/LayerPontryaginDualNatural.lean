/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.PontryaginColimitLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerPontryaginDual

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerCohIsoNaturality


/-!
# Naturality of the layer Pontryagin duality: the `FiniteGrp` natural isomorphism

The pointwise layer duality
`ContinuousCohomology.layerPontryaginDualEquiv G U`
(`CFT/ProfiniteCohomology/LayerPontryaginDual.lean`) provides, for each open
normal subgroup `U`, a `ContinuousMulEquiv`
`PontryaginDual (Multiplicative H²(G/U, ℤ)) ≃ₜ* Group.Abelianization (G ⧸ U)`.
This module promotes that pointwise family to a **natural isomorphism** of
functors `OpenNormalSubgroup G ⥤ FiniteGrp`:

  `finiteLayerPontryaginDualFunctor G ≅ abelianizedFiniteQuotientFunctor G`.

* `finiteLayerPontryaginDualIsoComponent G U` : the object-level `FiniteGrp`
  isomorphism obtained from `layerPontryaginDualEquiv G U` (its underlying
  `MulEquiv`). This is sorry/axiom-free.
* `finiteLayerPontryaginDualNatIso G` : the packaged `NatIso`
  (`NatIso.ofComponents`). Its **naturality square** — for `f : U ⟶ K`,
  ```
     PD(H²(G/U)) --layerEquiv_U--> Ab(G/U)
        | PontryaginDual.map(infl)     | Group.Abelianization.map(quotmap)
     PD(H²(G/K)) --layerEquiv_K--> Ab(G/K)
  ```
  — is proved (`layerPontryaginDualEquiv_naturality`) by reducing to the
  finite-level naturality of `TateCohomology.hTwoZDualIsoAbelianization`
  (`hTwoZDualIsoAbelianization_naturality`), the naturality of `layerCohIso`
  (`layerCohIso_naturality`), and the Pontryagin/`CharacterModule` reconciliation
  (`characterModulePontryaginDualEquiv_symm_naturality`).  Sorry/axiom-free.

All decls carry the anchor `blueprint.tex foundations:H-2-ab (Prop. 1.20)`.
-/

@[expose] public section

open CategoryTheory Opposite TateCohomology ContinuousCohomology.profiniteAbelianization

namespace ContinuousCohomology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Object-level component** of the layer duality natural isomorphism: for an
open normal subgroup `U`, the `FiniteGrp` isomorphism
`H²(G/U, ℤ)^∨ ≅ (G/U)ᵃᵇ` obtained from the underlying `MulEquiv` of the pointwise
topological duality `layerPontryaginDualEquiv G U`.  Sorry/axiom-free. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), layer clause
noncomputable def finiteLayerPontryaginDualIsoComponent (U : OpenNormalSubgroup G) :
    (finiteLayerPontryaginDualFunctor G).obj U ≅
      (abelianizedFiniteQuotientFunctor G).obj U :=
  letI : TopologicalSpace
      ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⊥
  letI : TopologicalSpace (Group.Abelianization (G ⧸ U.toSubgroup)) := ⊥
  let e := (layerPontryaginDualEquiv G U).toMulEquiv
  { hom := FiniteGrp.ofHom e.toMonoidHom
    inv := FiniteGrp.ofHom e.symm.toMonoidHom
    hom_inv_id := by
      apply ConcreteCategory.ext
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ConcreteCategory.ext
      ext x
      exact e.apply_symm_apply x }

-- Long proof (≈55 lines), the three questions.  (1) Necessary?  Mostly: a third of it is the
-- instance block (`Fintype`/`⊥`-topology/`Finite`/`DiscreteTopology` on the two layers) that the
-- statement's own `haveI`/`letI` prelude forces the proof to repeat; the mathematics is three
-- steps (bridge naturality `h1`, character extensionality, `layerCohIso_naturality`).
-- (2) Lemma or construction?  The repeated block is a construction smell of the statement
-- (instances carried inline instead of as named instances on `finiteLayerSystem`), which the
-- port cannot change (statements are `port-source`'s); no general lemma is hiding in the three
-- steps.  (3) Strategy: direct, not circular (it uses only upstream naturality lemmas).
-- Remaining seam is upstream: the `change` crosses Mathlib's plain-`def` `CharacterModule` (and
-- `CharacterModule.dual`), under which the goal is not type-correct at `.implicit`; our
-- `layerCongrAdd`/`layerCohAddEquiv` are `@[implicit_reducible]` wrappers.
open Opposite TateCohomology in
omit [TotallyDisconnectedSpace G] in
/-- **Character-module identity underlying the layer naturality.** After stripping
the `characterModulePontryaginDualEquiv` and `layerCongrAdd` bridges, the two routes
of the layer square agree at the level of characters of `H²(G/K,ℤ)`: transporting
`χ` down the dual transition then congruing to `H²(G/K)` equals the `CharacterModule`
dual of the inflation `hTwoZInduced φ` applied to the `H²(G/U)`-character. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), character-module identity
theorem layerNaturality_charModuleId {U K : OpenNormalSubgroup G} (f : U ⟶ K)
    (χ : PontryaginDual
      (Multiplicative ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)))) :
    haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
    haveI := Fintype.ofFinite (G ⧸ K.toSubgroup)
    letI : TopologicalSpace
        ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⊥
    letI : TopologicalSpace
        ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) := ⊥
    haveI : Finite ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) :=
      finite_hTwoLayer G U
    haveI : Finite ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) :=
      finite_hTwoLayer G K
    haveI : DiscreteTopology
        ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⟨rfl⟩
    haveI : DiscreteTopology
        ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) := ⟨rfl⟩
    (layerCongrAdd G K) (Multiplicative.toAdd
        ((characterModulePontryaginDualEquiv
            ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K))).symm
          (PontryaginDual.map
            (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op)) χ)))
      = CharacterModule.dual (hTwoZInduced (layerQuotMap (leOfHom f))).hom
          ((layerCongrAdd G U) (Multiplicative.toAdd
            ((characterModulePontryaginDualEquiv
                ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))).symm χ))) := by
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have := Fintype.ofFinite (G ⧸ K.toSubgroup)
  let : TopologicalSpace
      ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⊥
  let : TopologicalSpace
      ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) := ⊥
  have : Finite ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) :=
    finite_hTwoLayer G U
  have : Finite ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) :=
    finite_hTwoLayer G K
  have : DiscreteTopology
      ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⟨rfl⟩
  have : DiscreteTopology
      ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) := ⟨rfl⟩
  -- Abbreviations.
  set g := (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op with hg
  set cU : CharacterModule ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) :=
    Multiplicative.toAdd
      ((characterModulePontryaginDualEquiv
          ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))).symm χ) with hcU
  -- Factor 1: `symm`-naturality of the Pontryagin/CharacterModule bridge.
  have h1 :
      Multiplicative.toAdd
        ((characterModulePontryaginDualEquiv
            ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K))).symm
          (PontryaginDual.map (layerHomToMulCont g) χ))
        = cU.comp g.hom.toAddMonoidHom := by
    have := characterModulePontryaginDualEquiv_symm_naturality
      (g := g.hom.toAddMonoidHom) χ
    rw [hcU]
    rw [show layerHomToMulCont g
          = multiplicativeCtsHom g.hom.toAddMonoidHom from rfl]
    rw [this]
    rfl
  -- Reduce to a map equality via character extensionality.
  ext y
  rw [h1]
  -- Unfold `layerCongrAdd`, `CharacterModule.dual`, `CharacterModule.comp` applications.
  change cU (g.hom ((layerCohAddEquiv G K).symm y))
    = cU ((layerCohAddEquiv G U).symm
        ((hTwoZInduced (layerQuotMap (leOfHom f))).hom y))
  -- The two inner maps `H²(G/K) → (finite layer U)` agree, from `layerCohIso_naturality`.
  congr 1
  -- `g.hom ((layerCohAddEquiv K).symm y) = (layerCohAddEquiv U).symm (hTwoZInduced φ y)`.
  have h := layerCohIso_naturality (G := G) f ((layerCohAddEquiv G K).symm y)
  rw [show (layerCohIso G K) ((layerCohAddEquiv G K).symm y) = y from
      (layerCohAddEquiv G K).apply_symm_apply y] at h
  -- `h : layerCohIso U (g (symm y)) = hTwoZInduced φ y`; invert `layerCohAddEquiv U`.
  apply (layerCohAddEquiv G U).injective
  rw [AddEquiv.apply_symm_apply]
  exact h

-- Remaining seam is upstream: the closing `exact` crosses Mathlib's `MonoidHom.toAdditive`,
-- `AddMonoidHom.toIntLinearMap` and `LinearMap.restrictScalars` (the `CharacterModule` `ℤ`-module
-- diamond); our `abMap`/`abMapLin`/`charDualInduced`/`layerDualAddEquiv`/
-- `layerPontryaginDualEquiv` are `@[implicit_reducible]` wrappers.
open Opposite TateCohomology in
omit [TotallyDisconnectedSpace G] in
/-- **Pointwise naturality** of the layer duality equivalence.  For a morphism
`f : U ⟶ K` (i.e. `U ≤ K`) of open normal subgroups and a character `χ` in the
layer-`U` Pontryagin dual, transporting `χ` down the dual transition map and then
applying the layer-`K` duality equals applying the layer-`U` duality and then the
abelianization transition map `(G/U)ᵃᵇ → (G/K)ᵃᵇ`.

This is the underlying-`MulEquiv` content of the naturality square of
`finiteLayerPontryaginDualNatIso`; unwinding `layerPontryaginDualEquiv` it reduces
to the finite-level naturality of `TateCohomology.hTwoZDualIsoAbelianization`
(`hTwoZDualIsoAbelianization_naturality`), naturality of `layerCohIso`, and the
`characterModulePontryaginDualEquiv` reconciliation. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), pointwise naturality
theorem layerPontryaginDualEquiv_naturality {U K : OpenNormalSubgroup G}
    (f : U ⟶ K)
    (χ : PontryaginDual
      (Multiplicative ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)))) :
    letI : TopologicalSpace
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U)) := ⊥
    letI : TopologicalSpace
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op K)) := ⊥
    letI : TopologicalSpace (Group.Abelianization (G ⧸ U.toSubgroup)) := ⊥
    letI : TopologicalSpace (Group.Abelianization (G ⧸ K.toSubgroup)) := ⊥
    (layerPontryaginDualEquiv G K).toMulEquiv
        (PontryaginDual.map
          (layerHomToMulCont ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).map f.op)) χ)
      = Group.Abelianization.map (QuotientGroup.map _ _ (.id _) (leOfHom f))
          ((layerPontryaginDualEquiv G U).toMulEquiv χ) := by
  simp only [layerPontryaginDualEquiv_toMulEquiv]
  rw [layerPontryaginDualMulEquiv_apply, layerPontryaginDualMulEquiv_apply]
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have := Fintype.ofFinite (G ⧸ K.toSubgroup)
  simp only [MulEquiv.multiplicativeAdditive_apply, AddEquiv.toMultiplicative_apply_apply,
    toAdd_ofAdd]
  -- Character-module identity (Claim A): the inner `H²(G/K)`-character equals the
  -- `CharacterModule` dual of the inflation applied to the `H²(G/U)`-character.
  rw [layerNaturality_charModuleId G f χ]
  -- Finite-level naturality of `hTwoZDualIsoAbelianization` (Claim B).
  have hB := hTwoZDualIsoAbelianization_naturality
    (A := G ⧸ U.toSubgroup) (B := G ⧸ K.toSubgroup) (layerQuotMap (leOfHom f))
  have hBe := congrArg (fun m => (ModuleCat.Hom.hom m)
      ((layerCongrAdd G U) (Multiplicative.toAdd
        ((characterModulePontryaginDualEquiv
            ↑((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (op U))).symm χ)))) hB
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hBe
  -- Both `abMap`/`charDualInduced` unfold to the plain linear maps; finish definitionally.
  exact hBe.symm

/-- **The natural isomorphism** `finiteLayerPontryaginDualFunctor G ≅
abelianizedFiniteQuotientFunctor G` of functors `OpenNormalSubgroup G ⥤ FiniteGrp`,
assembled from the pointwise components `finiteLayerPontryaginDualIsoComponent`.

The naturality square for `f : U ⟶ K` reduces to the finite-level naturality of
`TateCohomology.hTwoZDualIsoAbelianization` (task chain
`foundations-14-3-4-3-1-1-*`), naturality of `layerCohIso`, and the
Pontryagin/`CharacterModule` reconciliation `characterModulePontryaginDualEquiv`,
via `layerPontryaginDualEquiv_naturality`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def finiteLayerPontryaginDualNatIso :
    finiteLayerPontryaginDualFunctor G ≅ abelianizedFiniteQuotientFunctor G :=
  NatIso.ofComponents (finiteLayerPontryaginDualIsoComponent G)
    (by
      -- Naturality square: reduce to the pointwise `MulEquiv` statement
      -- `layerPontryaginDualEquiv_naturality` via `ConcreteCategory.ext`.
      intro U K f
      apply ConcreteCategory.ext
      ext χ
      exact layerPontryaginDualEquiv_naturality G f χ)

/-- **Diagram isomorphism** (deliverable 2): whiskering the `FiniteGrp` natural
isomorphism `finiteLayerPontryaginDualNatIso G` with `forget₂ FiniteGrp
ProfiniteGrp` gives an isomorphism of the two `ProfiniteGrp.{0}`-valued diagrams
`finiteLayerPontryaginDualDiagram G ≅ abelianizedDiagram G`.  Both diagrams are,
by definition, the corresponding `FiniteGrp`-functor postcomposed with
`forget₂ FiniteGrp ProfiniteGrp`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def finiteLayerPontryaginDualDiagramIso :
    finiteLayerPontryaginDualDiagram G ≅ abelianizedDiagram G :=
  Functor.isoWhiskerRight (finiteLayerPontryaginDualNatIso G) (forget₂ FiniteGrp ProfiniteGrp)

/-- **Limit isomorphism** (deliverable 3): the middle `ContinuousMulEquiv`
```
ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)
  ≃ₜ* CategoryTheory.Limits.limit (abelianizedDiagram G)
```
bridging the explicit `ProfiniteGrp.limit` of the layer-dual diagram to the
categorical `Limits.limit` of the abelianized diagram.  It is the composite in
`ProfiniteGrp` of `Limits.limit.isoLimitCone ⟨_, ProfiniteGrp.limitConeIsLimit _⟩`
(explicit limit ≅ categorical limit) with `HasLimit.isoOfNatIso` of the diagram
iso `finiteLayerPontryaginDualDiagramIso G`, bundled into a `ContinuousMulEquiv`
via the underlying homeomorphism (`CompHausLike.homeoOfIso`) plus multiplicativity
of the iso's hom, exactly as in `continuousMulEquivAbelianizedLimit`.

This is the exact middle iso that `foundations-14-3-4-3` composes between
`finiteLayerPontryaginDualEquiv` and `continuousMulEquivAbelianizedLimit`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def continuousMulEquivLayerPontryaginDualLimit :
    ContinuousMulEquiv
      (ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G))
      (CategoryTheory.Limits.limit (abelianizedDiagram G) : ProfiniteGrp.{0}) :=
  let iso : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G) ≅
      (CategoryTheory.Limits.limit (abelianizedDiagram G) : ProfiniteGrp.{0}) :=
    (Limits.limit.isoLimitCone
      ⟨_, ProfiniteGrp.limitConeIsLimit (finiteLayerPontryaginDualDiagram G)⟩).symm
      ≪≫ Limits.HasLimit.isoOfNatIso (finiteLayerPontryaginDualDiagramIso G)
  { CompHausLike.homeoOfIso ((forget₂ ProfiniteGrp Profinite).mapIso iso) with
    map_mul' := map_mul iso.hom.hom }

omit [TotallyDisconnectedSpace G] in
/-- The underlying map of `continuousMulEquivLayerPontryaginDualLimit`: the comparison iso from the
explicit to the categorical limit of the layer-dual diagram, followed by `HasLimit.isoOfNatIso` of
the diagram iso — the API at the intended unfolding point of the definition. -/
theorem continuousMulEquivLayerPontryaginDualLimit_apply
    (w : ProfiniteGrp.limit (finiteLayerPontryaginDualDiagram G)) :
    continuousMulEquivLayerPontryaginDualLimit G w =
      (Limits.HasLimit.isoOfNatIso (finiteLayerPontryaginDualDiagramIso G)).hom
        ((Limits.limit.isoLimitCone
          ⟨_, ProfiniteGrp.limitConeIsLimit (finiteLayerPontryaginDualDiagram G)⟩).inv w) :=
  rfl

end ContinuousCohomology
