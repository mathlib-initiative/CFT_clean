/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResUSideColimitConjIntrinsic

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftIso


/-!
# Continuous change-of-group δ-naturality for the intrinsic σ-conjugation

This module proves the **continuous analogue of `TateCohomology.conj_comm_δ`**:
for a profinite group `G`, an open normal subgroup `U ⊴ G`, a discrete
`G`-module `A`, a degree `m` and every `σ : G`, the intrinsic continuous
σ-conjugation `ContinuousCohomology.uSideIntrinsicConj` (landed in
`ContinuousInfResUSideColimitConjIntrinsic.lean`) commutes with the connecting
map `δ` of the restricted defining short exact sequence
`resContShiftUpShortComplex`, transported to the forgotten continuous cohomology
objects through `forgottenContCohomologyObjIso`.

## Route (mirroring `conj_comm_δ`)

σ-conjugation is a change-of-group *self*-transport of the restricted defining
SES over `↥U` (`U ⊴ G` so the inner automorphism `c_σ : ↥U ≃ₜ* ↥U`, `u ↦ σuσ⁻¹`,
of `uSideConjContinuousMulEquiv` is a self-equivalence, paired with the
coefficient iso `a ↦ σ·a`, `uSideConjCoeffIso`).  The three vertical cochain maps
of the induced morphism of short exact sequences of **forgotten continuous
homogeneous cochain complexes** (`forgottenContCochainComplex`) are the
group-transport-plus-coefficient cochain maps coming from
`continuousCohomologyHomogeneousCochainsPull φ` composed with the coefficient
iso, forgotten via `forgetCochainComplex`.  Their compatibility with the SES maps
is naturality of `continuousCohomologyHomogeneousCochainsPull` in the coefficient
together with naturality of `uSideConjCoeffIso` in the module
(`uSideConjCoeffIso_naturality`), assembled here as the natural transformation
`uSideConjForgottenNatTrans`.  Applying
`HomologicalComplex.HomologySequence.δ_naturality` to this self-morphism of SES
gives the **raw δ-square** (`uSideConjHomForget_comm_δ`), and
`forgetHomologyNatIso` naturality identifies the homology-level vertical maps with
`uSideIntrinsicConj` (`uSideConjHomForget_comm_objIso`).  The two facts combine
into the deliverable `uSideIntrinsicConj_comm_δ`.

## Main results

* `uSideConjCochainMap A U σ` — the cochain-level conjugation endomorphism of
  `homogeneousCochains k ↥U (discreteModel (res A))` (coefficient iso then group
  transport).
* `uSideConjHomForget A U σ i` — its degree-`i` homology at the forgotten
  continuous cohomology level.
* `uSideConjHomForget_comm_δ` — the raw δ-square (part (a)).
* `uSideConjHomForget_comm_objIso` — identification with `uSideIntrinsicConj`
  through `forgottenContCohomologyObjIso` (part (b)).
* `uSideIntrinsicConj_comm_δ` — **the deliverable**: `δ` commutes with the
  intrinsic conjugation, transported to the forgotten continuous cohomology
  objects.

-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — σ_* ∘ δ = δ ∘ σ_*
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ContinuousCohomology

universe u

section ConjDelta

open Representation

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U : OpenNormalSubgroup G)

/-- `↥U` is compact for an open normal subgroup `U` of a profinite group `G`
(closed subset of the compact `G`). Provided as an instance so the connecting
map `δ` over `↥U` typechecks in the statements below. -/
instance openNormalSubgroup_compactSpace : CompactSpace ↥(U : Subgroup G) :=
  isCompact_iff_compactSpace.mp (OpenNormalSubgroup.isClosed_coe U).isCompact

/-- **The cochain-level σ-conjugation endomorphism** of the continuous homogeneous
cochain complex of `discreteModel (res A)` over `↥U`: apply the coefficient iso
`a ↦ σ·a` (`uSideConjCoeffIso`), then the group-transport cochain iso along the
inner automorphism `c_σ : ↥U ≃ₜ* ↥U`
(`continuousCohomologyHomogeneousCochainsPull`). Its degree-`i` homology,
forgotten, is the intrinsic conjugation `uSideIntrinsicConj`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the functor `homogeneousCochains k ↥U` is
object-level upstream; its coefficient functoriality is `homogeneousCochainsFunctor k ↥U`, and the
group transport `continuousCohomologyHomogeneousCochainsPull` is an object-level iso.) -/
-- blueprint.tex foundations:conj (Prop. 1.18) — conjugation cochain map (coeff then group)
noncomputable def uSideConjCochainMap (A : Rep.{u, u, u} k G) (σ : G) :
    TopRep.homogeneousCochains (discreteModel (Rep.res (U : Subgroup G).subtype A)) ⟶
      TopRep.homogeneousCochains (discreteModel (Rep.res (U : Subgroup G).subtype A)) :=
  (homogeneousCochainsFunctor k ↥(U : Subgroup G)).map (uSideConjCoeffIso A U σ).hom ≫
    (continuousCohomologyHomogeneousCochainsPull (uSideConjContinuousMulEquiv U σ)
      (discreteModel (Rep.res (U : Subgroup G).subtype A))).hom

-- blueprint.tex foundations:conj (Prop. 1.18) — naturality of the conjugation coefficient
omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Naturality of the conjugation coefficient iso in the module.** For a
morphism `f : A ⟶ A'` of `G`-representations, the coefficient iso
`uSideConjCoeffIso _ U σ` (underlying map `a ↦ σ·a = ρ σ`) is natural: this is
the equivariance `A'.ρ σ (f a) = f (A.ρ σ a)` (`hom_comm_apply`). The continuous
analogue of `TateCohomology.conjCoeff_naturality`.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `Action.res (TopModuleCat k) c_σ` →
`TopRep.resFunctor` along the bundled `contHom c_σ`.) -/
lemma uSideConjCoeffIso_naturality (σ : G) {A A' : Rep.{u, u, u} k G} (f : A ⟶ A') :
    discreteModelFunctor.map ((Rep.resFunctor (U : Subgroup G).subtype).map f) ≫
        (uSideConjCoeffIso A' U σ).hom =
      (uSideConjCoeffIso A U σ).hom ≫
        (TopRep.resFunctor ((contHom (uSideConjContinuousMulEquiv U σ) :
            ↥(U : Subgroup G) →ₜ* ↥(U : Subgroup G)) : ↥(U : Subgroup G) →* ↥(U : Subgroup G))).map
          (discreteModelFunctor.map ((Rep.resFunctor (U : Subgroup G).subtype).map f)) := by
  ext a
  -- Underlying: `A'.ρ σ (f a) = f (A.ρ σ a)`, i.e. `f` is `G`-equivariant.
  exact (hom_comm_apply f σ a).symm

/-- **The conjugation coefficient iso as a natural transformation** in the
module: `resFunctor U.subtype ⋙ discreteModelFunctor ⟶ … ⋙ TopRep.resFunctor c_σ`, with
component the coefficient iso `uSideConjCoeffIso`; naturality is
`uSideConjCoeffIso_naturality`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — coefficient iso, natural in the module
noncomputable def uSideConjCoeffNatTrans (σ : G) :
    Rep.resFunctor (U : Subgroup G).subtype ⋙ discreteModelFunctor ⟶
      Rep.resFunctor (U : Subgroup G).subtype ⋙ discreteModelFunctor ⋙
        TopRep.resFunctor (k := k) ((contHom (uSideConjContinuousMulEquiv U σ) :
            ↥(U : Subgroup G) →ₜ* ↥(U : Subgroup G)) : ↥(U : Subgroup G) →* ↥(U : Subgroup G)) where
  app A := (uSideConjCoeffIso A U σ).hom
  naturality _ _ f := uSideConjCoeffIso_naturality U σ f

/-- **The morphism of short exact sequences of forgotten continuous cochain
complexes induced by σ-conjugation**, as a natural transformation of the functor
`Rep.resFunctor U.subtype ⋙ forgottenContCochainComplex`, with component the forgotten
cochain conjugation map `uSideConjCochainMap` (`uSideConjForgottenNatTrans_app`).

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: upstream the group transport
`continuousCohomologyHomogeneousCochainsPull` is object-level, so the whiskered composite of
`port-source` is assembled componentwise; naturality is `uSideConjCoeffNatTrans`'s naturality
followed by `continuousCohomologyHomogeneousCochainsPull_naturality`.) -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — conjugation SES morphism (continuous)
noncomputable def uSideConjForgottenNatTrans (σ : G) :
    Rep.resFunctor (U : Subgroup G).subtype ⋙
        forgottenContCochainComplex (k := k) (H := ↥(U : Subgroup G)) ⟶
      Rep.resFunctor (U : Subgroup G).subtype ⋙
        forgottenContCochainComplex (k := k) (H := ↥(U : Subgroup G)) where
  app A := (forgetCochainComplex k).map (uSideConjCochainMap U A σ)
  naturality {A A'} f := by
    have hn := uSideConjCoeffIso_naturality U σ f
    have hp := continuousCohomologyHomogeneousCochainsPull_naturality
      (uSideConjContinuousMulEquiv U σ)
      (discreteModelFunctor.map ((Rep.resFunctor (U : Subgroup G).subtype).map f))
    simp only [Functor.comp_map, forgottenContCochainComplex, uSideConjCochainMap] at hn hp ⊢
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, Category.assoc,
      Category.assoc]
    congr 1

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The degree-`A` component of `uSideConjForgottenNatTrans` is the forgotten
cochain conjugation map. Definitional. -/
lemma uSideConjForgottenNatTrans_app (σ : G) (A : Rep.{u, u, u} k G) :
    (uSideConjForgottenNatTrans U σ).app A =
      (forgetCochainComplex k).map (uSideConjCochainMap U A σ) :=
  rfl

/-- **The homology-level (forgotten) σ-conjugation** on `Hⁱ_cont(↥U, res A)`: the
degree-`i` homology of the forgotten cochain conjugation map. Identified with the
intrinsic conjugation `uSideIntrinsicConj` in `uSideConjHomForget_comm_objIso`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — homology-level conjugation transport
noncomputable def uSideConjHomForget (A : Rep.{u, u, u} k G) (σ : G) (i : ℕ) :
    (forgottenContCohomologyFunctor i).obj (Rep.res (U : Subgroup G).subtype A) ⟶
      (forgottenContCohomologyFunctor i).obj (Rep.res (U : Subgroup G).subtype A) :=
  HomologicalComplex.homologyMap ((uSideConjForgottenNatTrans U σ).app A) i

-- blueprint.tex foundations:conj (Prop. 1.18) — uSideIntrinsicConj = forget(homology(ccm))
omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The intrinsic conjugation `uSideIntrinsicConj` is the forgotten degree-`i`
homology of the cochain conjugation map `uSideConjCochainMap`. Unfolds
`continuousCohomologyTransport` / `continuousCohomologyResNatIso` and pushes the
degree-`i` homology functor through the composite. -/
lemma uSideIntrinsicConj_eq_forget_homology (A : Rep.{u, u, u} k G) (σ : G) (i : ℕ) :
    uSideIntrinsicConj A U i σ =
      (forgetTopModuleCat k).map
        ((HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) i).map
          (uSideConjCochainMap U A σ)) := by
  rw [uSideIntrinsicConj]
  congr 1
  rw [continuousCohomologyTransport, Functor.mapIso_hom, continuousCohomologyCochainsTransport_hom,
    uSideConjCochainMap]
  rfl

-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — δ-square (continuous)
/-- **Part (a): the raw δ-square.** The homology-level (forgotten) σ-conjugation
commutes with the connecting map `δ` of the restricted defining SES, at the
forgotten continuous cohomology level. This is
`HomologicalComplex.HomologySequence.δ_naturality` applied to the self-morphism
of SES `uSideConjForgottenNatTrans`. -/
theorem uSideConjHomForget_comm_δ (A : Rep.{u, u, u} k G) (hA : IsDiscrete A) (σ : G) (m : ℕ) :
    δ (resContShiftUpShortComplex_shortExact A (U : Subgroup G))
          (isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)) m (m + 1) rfl ≫
        uSideConjHomForget U A σ (m + 1) =
      uSideConjHomForget U (contShiftUp A) σ m ≫
        δ (resContShiftUpShortComplex_shortExact A (U : Subgroup G))
          (isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)) m (m + 1) rfl := by
  have hSE := resContShiftUpShortComplex_shortExact A (U : Subgroup G)
  have hX₂ : IsDiscrete (resContShiftUpShortComplex A (U : Subgroup G)).X₂ :=
    isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)
  have hS := map_forgottenContCochainComplex_shortExact hSE hX₂
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    ((contShiftUpShortComplex A).mapNatTrans (uSideConjForgottenNatTrans U σ)) hS hS m (m + 1) rfl
  rw [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃] at hnat
  exact hnat

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Part (b): identification with the intrinsic conjugation.** Through the
comparison iso `forgottenContCohomologyObjIso`, the homology-level (forgotten)
σ-conjugation `uSideConjHomForget` equals the intrinsic conjugation
`uSideIntrinsicConj`. This is naturality of `forgetHomologyNatIso` (forget
commutes with homology) applied to the cochain conjugation map. -/
-- blueprint.tex foundations:conj (Prop. 1.18) — homology-level ↔ intrinsic conjugation
theorem uSideConjHomForget_comm_objIso (A : Rep.{u, u, u} k G) (σ : G) (i : ℕ) :
    uSideConjHomForget U A σ i ≫
        (forgottenContCohomologyObjIso i (Rep.res (U : Subgroup G).subtype A)).hom =
      (forgottenContCohomologyObjIso i (Rep.res (U : Subgroup G).subtype A)).hom ≫
        uSideIntrinsicConj A U i σ := by
  rw [uSideIntrinsicConj_eq_forget_homology, uSideConjHomForget, uSideConjForgottenNatTrans_app,
    forgottenContCohomologyObjIso_hom]
  exact (forgetHomologyNatIso i).hom.naturality (uSideConjCochainMap U A σ)

/-- Abstract category-theoretic core of the deliverable: given isos `P`, `Q`, a
map `d`, endomorphisms `hcsu`, `hA`, `f`, `g` with the raw square `d ≫ hA = hcsu ≫ d`
and the two conjugation identifications `hcsu ≫ P.hom = P.hom ≫ f`,
`hA ≫ Q.hom = Q.hom ≫ g`, the transported endomorphisms commute with the
transported connecting map. Proved over abstract objects so the concrete
deliverable is a single application (no rewriting through the large forgotten
continuous cohomology objects). -/
private lemma conjDeltaCombine {C : Type*} [Category C] {W W' X Z : C}
    (P : W ≅ X) (Q : W' ≅ Z) (d : W ⟶ W') (hcsu : W ⟶ W) (hA : W' ⟶ W')
    (f : X ⟶ X) (g : Z ⟶ Z)
    (ha : d ≫ hA = hcsu ≫ d)
    (hbcsu : hcsu ≫ P.hom = P.hom ≫ f)
    (hbA : hA ≫ Q.hom = Q.hom ≫ g) :
    f ≫ P.inv ≫ d ≫ Q.hom = P.inv ≫ d ≫ Q.hom ≫ g := by
  have hf : f ≫ P.inv = P.inv ≫ hcsu := by
    rw [Iso.comp_inv_eq, Category.assoc, hbcsu, ← Category.assoc, P.inv_hom_id,
      Category.id_comp]
  rw [← Category.assoc f, hf, Category.assoc, ← Category.assoc hcsu d, ← ha,
    Category.assoc d hA Q.hom, hbA]

/-- **The transported connecting map** `objIso.inv ≫ δ ≫ objIso.hom` on the
forgotten continuous cohomology objects — definitionally the `coefIso.hom` of
`continuousInfResShiftStepRightApexIso`.  Packaging it as a def with `forgetTop`
endpoints keeps the deliverable's statement cheap to elaborate (the expensive
`X.Xᵢ ≡ res …` defeqs on the large forgotten cohomology objects are resolved once,
here).

`@[implicit_reducible]`: a transparent wrapper — a composite of three known maps. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — transported connecting map
@[implicit_reducible]
noncomputable def uSideForgottenδConj (A : Rep.{u, u, u} k G) (hA : IsDiscrete A) (m : ℕ) :
    (forgetTopModuleCat k).obj (continuousCohomology m
        (discreteModel (Rep.res (U : Subgroup G).subtype (contShiftUp A)))) ⟶
      (forgetTopModuleCat k).obj (continuousCohomology (m + 1)
        (discreteModel (Rep.res (U : Subgroup G).subtype A))) :=
  (forgottenContCohomologyObjIso m (Rep.res (U : Subgroup G).subtype (contShiftUp A))).inv ≫
    δ (resContShiftUpShortComplex_shortExact A (U : Subgroup G))
      (isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)) m (m + 1) rfl ≫
    (forgottenContCohomologyObjIso (m + 1) (Rep.res (U : Subgroup G).subtype A)).hom

-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — σ_* ∘ δ = δ ∘ σ_*
-- Budget: the `exact conjDeltaCombine` glue unfolds `uSideForgottenδConj` and
-- matches its `objIso.inv ≫ δ ≫ objIso.hom` endpoints against the abstract
-- combine-lemma conclusion, crossing the forgotten↔continuous cohomology junction
-- once (the same genuine defeq cost as `uSideForgottenδConj`'s own def and the
-- neighbouring shift-step iso defs in `ContinuousInfResExact.lean`).  It now passes
-- within the default heartbeat budget (no `maxHeartbeats` option); not a loop.
/-- **The deliverable.** The intrinsic continuous σ-conjugation commutes with the
transported connecting map `uSideForgottenδConj` (definitionally the `coefIso.hom`
of `continuousInfResShiftStepRightApexIso`):
  `uSideIntrinsicConj (contShiftUp A) U m σ ≫ coefIso.hom`
    `= coefIso.hom ≫ uSideIntrinsicConj A U (m + 1) σ`.
This is the continuous analogue of `TateCohomology.conj_comm_δ` at the level the
right-δ apex iso needs.  It combines part (a) (`uSideConjHomForget_comm_δ`, the raw
δ-square) and part (b) (`uSideConjHomForget_comm_objIso`, identification of the
homology-level forgotten conjugation with `uSideIntrinsicConj`) through the pure
category algebra of `conjDeltaCombine`.  No new hypotheses on `A`.

Universes on `contShiftUp` are pinned to `.{u}` (matching
`continuousInfResShiftStepRightApexIso`): leaving them implicit makes the
composite's endpoint `isDefEq` chase a stuck `max ?u ?v =?= u` universe
constraint, which is the sole driver of the otherwise-unbounded statement
elaboration cost (ELABORATION.md technique 6). -/
theorem uSideIntrinsicConj_comm_δ (A : Rep.{u, u, u} k G) (hA : IsDiscrete A)
    (σ : G) (m : ℕ) :
    uSideIntrinsicConj (contShiftUp.{u} A) U m σ ≫ uSideForgottenδConj U A hA m =
      uSideForgottenδConj U A hA m ≫ uSideIntrinsicConj A U (m + 1) σ := by
  unfold uSideForgottenδConj
  exact conjDeltaCombine
    (forgottenContCohomologyObjIso m (Rep.res (U : Subgroup G).subtype (contShiftUp.{u} A)))
    (forgottenContCohomologyObjIso (m + 1) (Rep.res (U : Subgroup G).subtype A))
    (δ (resContShiftUpShortComplex_shortExact A (U : Subgroup G))
      (isDiscrete_res (contInd A) (U : Subgroup G) (isDiscrete_contInd hA)) m (m + 1) rfl)
    (uSideConjHomForget U (contShiftUp.{u} A) σ m) (uSideConjHomForget U A σ (m + 1))
    (uSideIntrinsicConj (contShiftUp.{u} A) U m σ) (uSideIntrinsicConj A U (m + 1) σ)
    (uSideConjHomForget_comm_δ U A hA σ m)
    (uSideConjHomForget_comm_objIso U (contShiftUp.{u} A) σ m)
    (uSideConjHomForget_comm_objIso U A σ (m + 1))

end ConjDelta

end ContinuousCohomology
