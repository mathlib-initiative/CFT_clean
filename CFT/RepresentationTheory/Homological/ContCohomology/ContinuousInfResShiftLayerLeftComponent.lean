/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeft

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftLayerDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced


/-!
# The per-layer source-term δ-bridge component isomorphism

For a layer `V ≤ U` (open normal) of a profinite group `G`, a discrete
`G`-module `B`, and a degree `m`, this module builds the per-layer component
isomorphism

  `contShiftUpFiniteShiftLeftIso B m U V (hyps) :`
  `  layerInfResShiftLeftObj B (m+2) U V ≅`
  `    groupCohomology (Rep.quotientToInvariants (contShiftUp B) U) (m+2)`

where (see `ContinuousInfResShiftLayerLeft.lean`)

  `layerInfResShiftLeftObj B (m+2) U V`
    `= groupCohomology ((shiftUp (B^V)).quotientToInvariants (U⧸V)) (m+2)`
    `= Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`,

and the RHS is the constant value `Hᵐ⁺²(G⧸U, (contShiftUp B)^U)` of
`layerInfResLeft (contShiftUp B) (m+2) U` (`ContinuousInfResDiagram.lean`).

## Route (two moves)

The component factors as `shiftLeftMoveA ≪≫ shiftLeftMoveB`:

* **`shiftLeftMoveA` — sub-quotient change of group.**  Moving the cohomology
  from the sub-quotient `(G⧸V)/(U⧸V)` to `G⧸U` via the group iso
  `layerQuotQuotEquiv h : (G⧸V)/(U⧸V) ≅ G⧸U` (`ContinuousInfResDiagram.lean`),
  using the SAME change-of-group machinery
  (`TateCohomology.groupCohomologyIsoOfCompatiblePair`) as `layerInfResLeftIso`,
  but for the SHIFTED coefficient `(shiftUp (B^V))^{U⧸V}`.  Unlike
  `layerInfResLeftIso` (which absorbs the coefficient iso `layerCoeffIso`), there
  is NO coefficient-level identification with a constant, so the target
  coefficient is the *genuine* transported module
  `W_V := Rep.res (layerQuotQuotEquiv h).symm ((shiftUp (B^V))^{U⧸V})`, a
  `G⧸U`-module that **varies with `V`** (`resSymmResSelfIso` supplies the trivial
  compatibility iso `Rep.res e (Rep.res e.symm W) ≅ W`).

* **`shiftLeftMoveB` — the dimension-shift δ-bridge on `G⧸U`.**  Identifying
  `Hᵐ⁺²(G⧸U, W_V)` with `Hᵐ⁺²(G⧸U, (contShiftUp B)^U)` at the cohomology level
  ONLY, via the SAME δ-bridge machinery as `contShiftUpFiniteLayerMatchIso`
  (`ContinuousInfResContShiftLayerDelta.lean`): both `W_V` and `(contShiftUp B)^U`
  dimension-shift to the common target `Hᵐ⁺³(G⧸U, B^U)`.  This is the analytic
  core; deferred to child `triviality-...-2-1-1-1` (see the `sorry -- proof:`
  site below).

## Faithfulness

There is NO fake coefficient-level iso `(shiftUp (B^V))^{U⧸V} ≅ (contShiftUp B)^U`;
the identification is genuinely only at the cohomology level (`shiftLeftMoveB`).
The honest, non-constant source term `layerInfResShiftLeftObj` is never collapsed
to a constant at the coefficient level.

-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TateCohomology (shiftUp groupCohomologyIsoOfCompatiblePair)

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/- The trivial `res`/`res.symm` cancellation coefficient iso
`Rep.res e (Rep.res e.symm A) ≅ A` is reused from `HomologyIndIsoCoinf.lean`
(`resSymmResSelfIso`): it is the compatible coefficient iso fed to
`groupCohomologyIsoOfCompatiblePair` in `shiftLeftMoveA`, where — unlike
`layerCoeffIso` in `layerInfResLeftIso` — no genuine coefficient identification
with a constant exists. -/

variable (B : Rep.{u, u, u} k G)

/-- **Move (a): the sub-quotient change-of-group iso** for the shifted
inflation-source coefficient.  For a layer `V ≤ U` (open normal) and degree
`m + 2`, transports the cohomology of `(shiftUp (B^V))^{U⧸V}` from the
sub-quotient `(G⧸V)/(U⧸V)` to `G⧸U` along `layerQuotQuotEquiv h`:

  `Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`
    `≅ Hᵐ⁺²(G⧸U, Rep.res (layerQuotQuotEquiv h).symm ((shiftUp (B^V))^{U⧸V}))`.

The transported coefficient `W_V` genuinely varies with `V`; there is NO
coefficient-level identification with `(contShiftUp B)^U`, so the compatibility
iso is the trivial `resSymmResSelfIso`.  Mirrors `layerInfResLeftIso`
(`ContinuousInfResDiagram.lean`) but for the SHIFTED coefficient. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — sub-quotient change of group (shifted source)
noncomputable def shiftLeftMoveA {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ) :
    groupCohomology
        ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
          (U.map (QuotientGroup.mk' V))) (m + 2)
      ≅ groupCohomology
        (Rep.res (layerQuotQuotEquiv h).symm.toMonoidHom
          ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
            (U.map (QuotientGroup.mk' V))))
        (m + 2) :=
  groupCohomologyIsoOfCompatiblePair (layerQuotQuotEquiv h)
    (resSymmResSelfIso (layerQuotQuotEquiv h)
      ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
        (U.map (QuotientGroup.mk' V)))) (m + 2)

/- **Move (b): the dimension-shift δ-bridge on `G⧸U`** for the shifted
inflation-source coefficient.  For a layer `V ≤ U` (open normal), the transported
source coefficient `W_V = Rep.res (layerQuotQuotEquiv h).symm ((shiftUp (B^V))^{U⧸V})`
and the continuous shift `(contShiftUp B)^U` have the SAME `G⧸U`-cohomology in
degree `m + 2`:

  `Hᵐ⁺²(G⧸U, W_V) ≅ Hᵐ⁺²(G⧸U, (contShiftUp B)^U)`,

because both dimension-shift to the common target `Hᵐ⁺³(G⧸U, B^U)`
(`= layerInfResLeft B (m+3) U` value) via the `contShiftUpLayerδIso` /
`resTopCohomIso` / `shiftUp_δ_G_iso` machinery of
`contShiftUpFiniteLayerMatchIso` (`ContinuousInfResContShiftLayerDelta.lean`),
restricted to `G⧸U` and its top subgroup.  The `h1V` supply feeds the
sub-quotient invariants SES of the source side; the `h1U` supply feeds the
`contShiftUp` invariants SES on `G⧸U`.  The identification is genuinely only at
the cohomology level; there is NO coefficient-level iso `W_V ≅ (contShiftUp B)^U`.
This is the analytic core, deferred to the child proof task. -/
-- blueprint.tex foundations:dim-shift / foundations:les — source-side δ-bridge on G⧸U

/-- **Leg (I): the `(contShiftUp B)^U` dimension-shift δ-bridge on `G⧸U`.**  For the
layer `U` (open normal) and degree `m`, the continuous shift `(contShiftUp B)^U`
dimension-shifts to the common target `Hᵐ⁺³(G⧸U, B^U)`:

  `Hᵐ⁺²(G⧸U, (contShiftUp B)^U) ≅ Hᵐ⁺³(G⧸U, B^U)`.

This is EXACTLY the `contShiftUp` side of `contShiftUpFiniteLayerMatchIso`
(`ContinuousInfResContShiftLayerDelta.lean`) restricted to the group `G⧸U` and
the top subgroup `⊤`: the `Rep.res ⊤`-flavoured connecting iso
`contShiftUpLayerδIso B U … ⊤ (m+1)` reconciled with whole-group `G⧸U`
cohomology via the top-subgroup comparison `resTopCohomIso`.  Fully built, no
sorry. -/
-- blueprint.tex foundations:dim-shift / foundations:les — contShiftUp side δ-bridge on G⧸U
noncomputable def shiftLeftMoveBRHS {U : Subgroup G} [U.Normal] (m : ℕ)
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology (Rep.quotientToInvariants (contShiftUp B) U) (m + 2)
      ≅ groupCohomology (Rep.quotientToInvariants B U) (m + 3) :=
  (resTopCohomIso (Rep.quotientToInvariants (contShiftUp B) U) (m + 2)).symm
    ≪≫ contShiftUpLayerδIso B U hUc hUopen hB h1U ⊤ (m + 1)
    ≪≫ resTopCohomIso (Rep.quotientToInvariants B U) (m + 3)

/- **Leg (II): the source-coefficient `W_V` dimension-shift δ-bridge on `G⧸U`.**
For a layer `V ≤ U` (open normal) and degree `m`, the transported source
coefficient `W_V = Rep.res (layerQuotQuotEquiv h).symm ((shiftUp (B^V))^{U⧸V})`
dimension-shifts to the SAME common target `Hᵐ⁺³(G⧸U, B^U)`:

  `Hᵐ⁺²(G⧸U, W_V) ≅ Hᵐ⁺³(G⧸U, B^U)`.

Route: move back to the sub-quotient `(G⧸V)/(U⧸V)` (undo `shiftLeftMoveA`), apply
the finite shiftUp dimension-shift SES of `B^V` over `(G⧸V)/(U⧸V)`, land on
`Hᵐ⁺³((G⧸V)/(U⧸V), (B^V)^{U⧸V})`, then `(B^V)^{U⧸V} ≅ B^U` via `layerCoeffIso`
and change of group to `G⧸U`.  The identification is genuinely only at the
cohomology level; NO coefficient-level iso `W_V ≅ (contShiftUp B)^U`.  This is
the analytic core of the source side, deferred to a child proof task. -/
-- blueprint.tex foundations:dim-shift / foundations:les — source side δ-bridge on G⧸U
/-! ### The layer group/coefficient transfer isomorphism

For `V ≤ U` open normal subgroups of `G`, the quotient map `mk' V : G →* G/V`
restricts to a surjection `↥U ↠ ↥(U.map (mk' V))` with kernel `V.subgroupOf U`,
giving the third-isomorphism group iso `↥U ⧸ (V.subgroupOf U) ≃* ↥(U.map (mk' V))`.
Along its inverse the `↥(U.map (mk' V))`-module `(B^V)|_{U⧸V}` is identified with
the `↥U ⧸ (V∩U)`-module `(res_U B)^{V∩U}` (restriction↔fixed-point commutation).
This is the arbitrary-`k`, profinite analogue of the ℤ-valued `hbarQuotEquiv` /
`resFixedTransferIso` of `CFT/ClassFormations/RelativeTNCohTrivialLayer.lean`. -/

/-- The surjection `↥U →* ↥(U.map (mk' V))` induced by `mk' V`: `x ↦ mk' V x`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the layer surjection `↥U ↠ ↥(U⧸V)`
def layerResMapHom {V U : Subgroup G} [V.Normal] :
    (U : Subgroup G) →* (U.map (QuotientGroup.mk' V)) where
  toFun x := ⟨QuotientGroup.mk' V x.val, Subgroup.mem_map_of_mem _ x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The underlying coset of `layerResMapHom x` is `mk' V x` — the API through which consumers
read `layerResMapHom` (instead of unfolding its structure literal). -/
theorem layerResMapHom_apply_coe {V U : Subgroup G} [V.Normal] (x : (U : Subgroup G)) :
    ((layerResMapHom (V := V) (U := U) x : U.map (QuotientGroup.mk' V)) : G ⧸ V)
      = QuotientGroup.mk' V x.val :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem layerResMapHom_surjective {V U : Subgroup G} [V.Normal] :
    Function.Surjective (layerResMapHom (G := G) (V := V) (U := U)) := by
  rintro ⟨y, hy⟩
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hy
  exact ⟨⟨u, hu⟩, Subtype.ext (layerResMapHom_apply_coe ⟨u, hu⟩)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem layerResMapHom_ker {V U : Subgroup G} [V.Normal] :
    (layerResMapHom (G := G) (V := V) (U := U)).ker = V.subgroupOf U := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hx
    have hx' : QuotientGroup.mk' V x.val = 1 :=
      (layerResMapHom_apply_coe x).symm.trans (congrArg Subtype.val hx)
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx'
  · intro hx
    apply Subtype.ext
    rw [layerResMapHom_apply_coe, OneMemClass.coe_one, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact hx

/-- **The layer group isomorphism** `↥U ⧸ (V.subgroupOf U) ≃* ↥(U.map (mk' V))`,
via the first isomorphism theorem applied to the surjection `layerResMapHom`
(kernel `V.subgroupOf U`).  Third isomorphism theorem for `V ≤ U`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `↥U/(V∩U) ≅ ↥(U⧸V)`
noncomputable def layerResMapEquiv {V U : Subgroup G} [V.Normal] :
    ((U : Subgroup G) ⧸ V.subgroupOf U) ≃* (U.map (QuotientGroup.mk' V)) :=
  (QuotientGroup.quotientMulEquivOfEq (layerResMapHom_ker (G := G) (V := V) (U := U))).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (layerResMapHom (G := G) (V := V) (U := U))
      layerResMapHom_surjective)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem layerResMapEquiv_mk {V U : Subgroup G} [V.Normal] (s : (U : Subgroup G)) :
    layerResMapEquiv (V := V) (QuotientGroup.mk s) = layerResMapHom s := by
  have hsymm :
      (QuotientGroup.quotientMulEquivOfEq (layerResMapHom_ker (G := G) (V := V) (U := U))).symm
        (QuotientGroup.mk s) = QuotientGroup.mk s := by
    apply (QuotientGroup.quotientMulEquivOfEq
      (layerResMapHom_ker (G := G) (V := V) (U := U))).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rw [layerResMapEquiv, MulEquiv.trans_apply, hsymm]
  exact QuotientGroup.kerLift_mk (layerResMapHom (G := G) (V := V) (U := U)) s

open Representation in
/-- **Restriction↔fixed-point linear identification** `(res_U B)^{V∩U} ≃ₗ (B^V)`,
the identity on underlying `B`-vectors: both are the submodule of `B`-vectors
fixed by `V` (using `V ≤ U`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `(res_U B)^{V∩U} = B^V`
noncomputable def layerResFixedLinearEquiv {V U : Subgroup G} [V.Normal] (h : V ≤ U) :
    invariants ((Rep.res (U : Subgroup G).subtype B).ρ.comp (V.subgroupOf U).subtype) ≃ₗ[k]
      invariants (B.ρ.comp V.subtype) where
  toFun x := ⟨x.val, by
    intro v
    exact x.property ⟨⟨(v : G), h v.property⟩, Subgroup.mem_subgroupOf.mpr v.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val, by
    intro m
    exact y.property ⟨((m.val : (U : Subgroup G)) : G), Subgroup.mem_subgroupOf.mp m.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Representation in
omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem layerResFixedLinearEquiv_apply_coe {V U : Subgroup G} [V.Normal] (h : V ≤ U)
    (x : invariants ((Rep.res (U : Subgroup G).subtype B).ρ.comp (V.subgroupOf U).subtype)) :
    ((layerResFixedLinearEquiv B h x : invariants (B.ρ.comp V.subtype)) : B) = x.val :=
  rfl

open Representation in
/-- **Restriction↔fixed-point representation isomorphism.** Along the group iso
`(layerResMapEquiv).symm : ↥(U.map (mk' V)) ≃* ↥U ⧸ (V∩U)`, the module
`(res_U B)^{V∩U}` (over `↥U ⧸ (V∩U)`) is identified with `(B^V)|_{U.map (mk' V)}`
(over `↥(U.map (mk' V))`). Identity on underlying `B`-vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `res_{U⧸V}(B^V) ≅ (res_U B)^{V∩U}`
noncomputable def layerResFixedRepIso {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    Rep.res (layerResMapEquiv (V := V) (U := U)).symm.toMonoidHom
        ((Rep.res (U : Subgroup G).subtype B).quotientToInvariants (V.subgroupOf U))
      ≅ Rep.res (U.map (QuotientGroup.mk' V)).subtype (Rep.quotientToInvariants B V) :=
  Rep.mkIso <| Representation.Equiv.mk (layerResFixedLinearEquiv B h) <| by
    intro g
    ext x
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective ((layerResMapEquiv (V := V) (U := U)).symm g)
    have hsg : layerResMapEquiv (V := V) (QuotientGroup.mk s) = g := by
      rw [hs]; exact (layerResMapEquiv (V := V) (U := U)).apply_symm_apply g
    have hg : ((g : U.map (QuotientGroup.mk' V)) : G ⧸ V) = QuotientGroup.mk' V (s : G) := by
      rw [layerResMapEquiv_mk] at hsg
      have hval := congrArg
        (fun z : U.map (QuotientGroup.mk' V) => (z : G ⧸ V)) hsg
      simpa [layerResMapHom] using hval.symm
    simp only [LinearMap.comp_apply, Rep.res_obj_ρ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, ← hs, hg,
      QuotientGroup.mk'_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]
    rfl

/-- **Layer coefficient/group transfer iso** for the finite `U⧸V`-layer.  For a
layer `V ≤ U` (open normal) and degree `n`, the `U⧸V = U.map (mk' V)`-cohomology
of the restricted `V`-fixed layer `(B^V)|_{U⧸V}` is identified with the
`(V.subgroupOf U)`-fixed-quotient cohomology of the restricted module `res_U B`
over `↥U`:

  `Hⁿ(U⧸V, (B^V)|_{U⧸V}) ≅ Hⁿ(↥U ⧸ (V ∩ U), (res_U B)^{V ∩ U})`.

This is the group iso `↥(U.map (mk' V)) ≅ ↥U ⧸ (V.subgroupOf U)` (third
isomorphism theorem, `V ≤ U`) combined with the restriction↔fixed-point
commutation `res_{U⧸V}(B^V) ≅ (res_U B)^{V∩U}`, fed to
`groupCohomologyIsoOfCompatiblePair` (mirroring the ℤ-valued
`ClassFieldTheory.isZero_res_fixedRep_of_isZero_quotient`, generalised to
arbitrary `k`).  Proof deferred to the child proof task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — res_{U⧸V}(Bⱽ) ≅ (res_U B)^{V∩U} transfer
noncomputable def layerResMapFixedRepIso {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (n : ℕ) :
    groupCohomology (Rep.res (U.map (QuotientGroup.mk' V)).subtype (Rep.quotientToInvariants B V)) n
      ≅ groupCohomology
        (Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype B) (V.subgroupOf U)) n :=
  groupCohomologyIsoOfCompatiblePair (layerResMapEquiv (V := V) (U := U)).symm
    (layerResFixedRepIso B h) n

-- Long proof (≈50 lines, two thirds comments; ≈28 code lines). Three questions (PORT_STANDARD
-- rule 7): the length is necessary — four genuinely different inputs are chained (compactness of
-- `↥U`, the inflation mono `mono_continuousInf_of_transition_mono`, the discrete-quotient
-- comparison `isZero_continuousCohomology_discreteModel_iff_groupCohomology` across
-- `relInvariantsDiscreteModelIso`, the group/coefficient transfer `layerResMapFixedRepIso`), each
-- once. It is itself the lemma extracted from `shiftLeftMoveBLHSStepSES` (whose proof it was, 79
-- lines); no construction is at fault. Not circular: it uses only upstream modules' API.
/-- **Finite-layer `H¹` vanishing from continuous `H¹` vanishing.**  For a layer `V ≤ U` of
normal subgroups of the profinite group `G` (`V` open, `U` closed) and a discrete `G`-module `B`,
if `H¹_cont(↥U, res_U B) = 0` then the finite `H¹(U⧸V, (B^V)|_{U⧸V}) = 0`: the continuous inflation
from the finite quotient layer `↥U ⧸ (V ∩ U)` is a monomorphism into a zero object, the layer is
discrete so its continuous cohomology is ordinary group cohomology, and the result is transferred
along `layerResMapFixedRepIso`.  Extracted from `shiftLeftMoveBLHSStepSES` (PORT_STANDARD rule 7);
the whole-`↥U` variant in `ContinuousInfResShiftLayerLeftMatchWholeU` repeats the same argument. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — finite-layer H¹ vanishing from H¹_cont(U) = 0
theorem isZero_groupCohomology_one_layerRes_of_isZero {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (hVopen : IsOpen (V : Set G)) (hUc : IsClosed (U : Set G)) (hB : IsDiscrete B)
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    IsZero (groupCohomology
      (Rep.res (U.map (QuotientGroup.mk' V)).subtype (Rep.quotientToInvariants B V)) 1) := by
  -- The profinite group `↥U` is compact (`U` closed in compact `G`).
  have : CompactSpace ↥(U : Subgroup G) :=
    isCompact_iff_compactSpace.mp hUc.isCompact
  -- `V`, packaged as an open normal subgroup of `G` (so `V ∩ U = restrictionONS U V`
  -- is an open normal subgroup of `↥U`).
  let Vons : OpenNormalSubgroup G :=
    { toSubgroup := V, isOpen' := hVopen, isNormal' := inferInstance }
  -- The continuous inflation of the discrete module `res_U B` from the finite
  -- quotient layer `↥U ⧸ (V ∩ U)` into `H¹_cont(↥U, res_U B)` is a
  -- monomorphism: `mono_continuousInf_of_transition_mono` at `n = 1`, whose
  -- per-layer transition monos `mono_continuousInflationMap` are unconditional at
  -- `n = 1` (their intermediate-vanishing hypothesis `1 ≤ i ≤ 0` is vacuous).
  -- (We use the UPSTREAM `mono_continuousInf_of_transition_mono`
  -- (`ContinuousInflationRestriction.lean`) rather than the downstream public API
  -- `mono_continuousInf` (`ContinuousInfResExact.lean`), so that this module stays
  -- upstream of `ContinuousInfResRecColim.lean` and the whole-`↥U` source δ-bridge
  -- natural iso can be assembled there — see `ContinuousInfResShiftLayerLeftMatchWholeU`.)
  have hmono : Mono (continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype B)) 1
      (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))) :=
    mono_continuousInf_of_transition_mono (Rep.res (U : Subgroup G).subtype B)
      (restrictionONS (U : Subgroup G) Vons) 1
      (isDiscrete_res (A := B) (H := (U : Subgroup G)) hB)
      (fun _ hW => mono_continuousInflationMap (Rep.res (U : Subgroup G).subtype B) 1
        le_rfl hW (fun i hi hle => (by omega : False).elim))
  -- Its target `H¹_cont(↥U, res_U B)` is zero (`h1U`), so its source
  -- `H¹_cont(↥U ⧸ (V ∩ U), (res_U B)^{V∩U})` is zero (mono into a zero object).
  have hsrc : IsZero (continuousCohomology 1
        ((TopRep.relInvariantsFunctor k
          (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))).obj
          (discreteModel (Rep.res (U : Subgroup G).subtype B)))) :=
    IsZero.of_mono (continuousInf (discreteModel (Rep.res (U : Subgroup G).subtype B)) 1
      (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))) h1U
  -- The quotient `↥U ⧸ (V ∩ U)` is discrete (`V ∩ U` open), so continuous
  -- cohomology of the discrete model agrees with ordinary group cohomology.
  have : DiscreteTopology (↥(U : Subgroup G) ⧸
      (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))) :=
    QuotientGroup.discreteTopology_iff.mpr
      (restrictionONS (U : Subgroup G) Vons).isOpen'
  have hfin : IsZero (groupCohomology
      (Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype B)
        (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))) 1) :=
    (isZero_continuousCohomology_discreteModel_iff_groupCohomology k _
      (Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype B)
        (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G))) 1).mp
      (hsrc.of_iso ((ContinuousCohomology.functor k _ 1).mapIso
        (relInvariantsDiscreteModelIso (Rep.res (U : Subgroup G).subtype B)
          (restrictionONS (U : Subgroup G) Vons : Subgroup ↥(U : Subgroup G)))).symm)
  -- Transfer along the group iso `↥(U.map (mk' V)) ≅ ↥U ⧸ (V ∩ U)` and the
  -- restriction↔fixed-point coefficient commutation.
  exact hfin.of_iso (layerResMapFixedRepIso B h 1)

/- **Leg (II), step (b): the finite shiftUp dimension-shift δ-iso over the
sub-quotient `(G⧸V)/(U⧸V)`.**  For a layer `V ≤ U` (open normal) and degree `m`,
the finite full-function shift `shiftUp (B^V)` of the layer coefficient
`B^V = Rep.quotientToInvariants B V` (a `G⧸V`-module) and `B^V` itself have, after taking
`U⧸V`-invariants (`quotientToInvariants (U.map (mk' V))`), degree-shifted
`(G⧸V)/(U⧸V)`-cohomologies:

  `Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V}) ≅ Hᵐ⁺³((G⧸V)/(U⧸V), (B^V)^{U⧸V})`.

This is the sub-quotient (`quotientToInvariants`-flavoured) analogue of the
whole-group finite dimension-shift `shiftUp_δ_G_iso`: it is the connecting
isomorphism of the layer-`U⧸V` invariants short exact sequence of the shiftUp
defining SES `0 → B^V → Ind_{G⧸V}(B^V) → shiftUp (B^V) → 0`, whose middle term
`(Ind_{G⧸V}(B^V))^{U⧸V}` is `(G⧸V)/(U⧸V)`-acyclic in the relevant degrees
(a Shapiro/coinduced-invariants acyclicity, mirroring
`isZero_groupCohomology_res_fixedRep_contInd` used in `contShiftUpLayerδIso`).
The identification is genuinely only at the cohomology level; NO coefficient-level
iso `(shiftUp (B^V))^{U⧸V} ≅ (B^V)^{U⧸V}` exists.  This is the analytic core of
the source leg, deferred to the child proof task. -/
-- blueprint.tex foundations:dim-shift / foundations:les — sub-quotient finite shiftUp δ-iso
/-- **The `U⧸V`-invariants short exact sequence of the finite shiftUp defining
SES** of the layer coefficient `A' = Rep.quotientToInvariants B V` (a `G⧸V`-module):
`0 → (A')^{U⧸V} → (Ind_{G⧸V}(A'))^{U⧸V} → (shiftUp A')^{U⧸V} → 0` over the
sub-quotient `(G⧸V)/(U⧸V)`.  Exactness at the ends is the automatic left-exactness
of `· ↦ ·^{U⧸V}`; right-exactness (`epi_g`) is the cohomological input
`epi_invariantsMidMap_of_h1_isZero` fed by the finite `H¹(U⧸V, res A') = 0`
vanishing `h1UV` (deduced from `h1U`).  Exposed as its own definition so that the
δ-naturality LEMMA A (`ContinuousInfResShiftLayerLeftMatch.lean`) can name it and
apply the general cross-group snake-lemma δ-naturality `map_comm_δ`. -/
-- blueprint.tex foundations:dim-shift / foundations:les — sub-quotient finite shiftUp SES
theorem shiftLeftMoveBLHSStepSES {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    ((TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).map
      (Rep.quotientToInvariantsFunctor (k := k) (U.map (QuotientGroup.mk' V)))).ShortExact :=
  -- `m`, `hVc`, `hUopen`, `h1V` are part of the `port-source` statement (its consumers pass the
  -- whole layer-hypothesis bundle) but unused by this proof; binder names are statement text, so
  -- they are kept and referenced here instead of being renamed `_m` (TechDebt.md §21).
  have _ := m
  have _ := hVc
  have _ := hUopen
  have _ := h1V
  -- The finite shiftUp defining SES of the layer coefficient `A' = Rep.quotientToInvariants B V`
  -- (a `G⧸V`-module):  `0 → A' → Ind_{G⧸V}(A') → shiftUp A' → 0`.
  have hS : (TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).ShortExact :=
    TateCohomology.shiftUpShortComplex_shortExact (Rep.quotientToInvariants B V)
  -- Right-exactness of the `U⧸V`-invariants of this SES is the vanishing of the
  -- finite `H¹(U⧸V, res A')` (`quotientToInvariantsFunctor` is only LEFT exact).
  -- This finite vanishing follows from `h1U` (continuous `H¹_cont(U, res B) = 0`)
  -- because `U⧸V = U/V` is a finite quotient layer of `U` and inflation from a
  -- finite quotient into continuous cohomology is injective
  -- (`isZero_groupCohomology_one_layerRes_of_isZero`).
  have h1UV := isZero_groupCohomology_one_layerRes_of_isZero B h hVopen hUc hB h1U
  -- The `U⧸V`-invariants short exact sequence over the sub-quotient
  -- `(G⧸V)/(U⧸V)`:  `0 → (A')^{U⧸V} → (Ind_{G⧸V}(A'))^{U⧸V} → (shiftUp A')^{U⧸V} → 0`.
  -- `mono_f` / `exact` are the automatic left-exactness of `· ↦ ·^{U⧸V}`
  -- (`quotientToInvariantsFunctor_map_mono_f` / `_map_exact`); `epi_g` is the
  -- cohomological right-exactness input `epi_invariantsMidMap_of_h1_isZero`
  -- (from `h1UV`), the `groupCohomology`-flavoured analogue of
  -- `contShiftUpInvariants_epi_g`.
  { exact := quotientToInvariantsFunctor_map_exact hS (U.map (QuotientGroup.mk' V))
    mono_f := quotientToInvariantsFunctor_map_mono_f hS (U.map (QuotientGroup.mk' V))
    epi_g := ClassFieldTheory.epi_invariantsMidMap_of_h1_isZero
      (U.map (QuotientGroup.mk' V)) hS h1UV }

noncomputable def shiftLeftMoveBLHSStep {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
          (U.map (QuotientGroup.mk' V))) (m + 2)
      ≅ groupCohomology
        ((Rep.quotientToInvariants B V).quotientToInvariants
          (U.map (QuotientGroup.mk' V))) (m + 3) :=
  -- The middle term `(Ind_{G⧸V}(A'))^{U⧸V}` is INDUCED over `(G⧸V)/(U⧸V)`
  -- (`isInduced_quotientToInvariants_ind`), hence acyclic in every positive
  -- degree (`isZero_groupCohomology_of_isInduced`) — the Shapiro/coinduced
  -- acyclicity mirroring `isZero_groupCohomology_res_fixedRep_contInd`.
  have hInd : TateCohomology.IsInduced
      (((TateCohomology.shiftUpShortComplex (Rep.quotientToInvariants B V)).map
        (Rep.quotientToInvariantsFunctor (k := k) (U.map (QuotientGroup.mk' V)))).X₂) :=
    TateCohomology.isInduced_quotientToInvariants_ind (Rep.quotientToInvariants B V)
      (U.map (QuotientGroup.mk' V))
  -- The connecting map `δ : Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp A')^{U⧸V}) →
  -- Hᵐ⁺³((G⧸V)/(U⧸V), (A')^{U⧸V})` is an iso because its middle term is acyclic
  -- in degrees `m+2, m+3` (`groupCohomology.isIso_δ_of_isZero`).
  @asIso _ _ _ _
    (groupCohomology.δ
      (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1V h1U) (m + 2) (m + 3) rfl)
    (groupCohomology.isIso_δ_of_isZero
      (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1V h1U) (m + 2)
      (TateCohomology.isZero_groupCohomology_of_isInduced hInd (m + 1))
      (TateCohomology.isZero_groupCohomology_of_isInduced hInd (m + 2)))

/-- The forward map of the sub-quotient finite shiftUp δ-iso `shiftLeftMoveBLHSStep`
is, by construction (`asIso`), the connecting map `groupCohomology.δ` of the
sub-quotient invariants SES `shiftLeftMoveBLHSStepSES`.  Holds by `rfl`. -/
theorem shiftLeftMoveBLHSStep_hom {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    (shiftLeftMoveBLHSStep B h m hVc hVopen hUc hUopen hB h1V h1U).hom
      = groupCohomology.δ
          (shiftLeftMoveBLHSStepSES B h m hVc hVopen hUc hUopen hB h1V h1U) (m + 2) (m + 3) rfl :=
  rfl

@[implicit_reducible]
noncomputable def shiftLeftMoveBLHS {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        (Rep.res (layerQuotQuotEquiv h).symm.toMonoidHom
          ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
            (U.map (QuotientGroup.mk' V))))
        (m + 2)
      ≅ groupCohomology (Rep.quotientToInvariants B U) (m + 3) :=
  -- Machine-checked reduction along the description's 3-step route through the
  -- sub-quotient `(G⧸V)/(U⧸V)`:
  --  (1) undo the change of group `shiftLeftMoveA` (source-coefficient leg), moving
  --      `Hᵐ⁺²(G⧸U, W_V)` back to `Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V})`;
  --  (2) apply the finite shiftUp dimension-shift δ-iso over the sub-quotient
  --      `shiftLeftMoveBLHSStep` (the sole remaining obligation, deferred to the
  --      child proof task), landing on `Hᵐ⁺³((G⧸V)/(U⧸V), (B^V)^{U⧸V})`;
  --  (3) identify `(B^V)^{U⧸V} ≅ B^U` and change group to `G⧸U` via the already
  --      built `layerInfResLeftIso`, landing on `Hᵐ⁺³(G⧸U, B^U)`.
  (shiftLeftMoveA B h m).symm
    ≪≫ shiftLeftMoveBLHSStep B h m hVc hVopen hUc hUopen hB h1V h1U
    ≪≫ layerInfResLeftIso (A := B) h (m + 3)

@[implicit_reducible]
noncomputable def shiftLeftMoveB {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) (m : ℕ)
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G))
    (hUc : IsClosed (U : Set G)) (hUopen : IsOpen (U : Set G))
    (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} U.subtype B)))) :
    groupCohomology
        (Rep.res (layerQuotQuotEquiv h).symm.toMonoidHom
          ((shiftUp (Rep.quotientToInvariants B V)).quotientToInvariants
            (U.map (QuotientGroup.mk' V))))
        (m + 2)
      ≅ groupCohomology (Rep.quotientToInvariants (contShiftUp B) U) (m + 2) :=
  -- Machine-checked reduction: compose the two dimension-shift δ-bridges through
  -- the COMMON target `Hᵐ⁺³(G⧸U, B^U)`.  Leg (I) `shiftLeftMoveBRHS` (contShiftUp
  -- side) is fully built; leg (II) `shiftLeftMoveBLHS` (source side) is the sole
  -- remaining obligation, deferred to the child proof task.
  shiftLeftMoveBLHS B h m hVc hVopen hUc hUopen hB h1V h1U
    ≪≫ (shiftLeftMoveBRHS B m hUc hUopen hB h1U).symm

/-- **The per-layer source-term δ-bridge component isomorphism** (deliverable (i)
of parent `-2-1`).  For a layer `V ≤ U` (open normal) and degree `m`, the
component isomorphism

  `layerInfResShiftLeftObj B (m+2) U V ≅`
  `  groupCohomology (Rep.quotientToInvariants (contShiftUp B) U) (m+2)`,

i.e. `Hᵐ⁺²((G⧸V)/(U⧸V), (shiftUp (B^V))^{U⧸V}) ≅ Hᵐ⁺²(G⧸U, (contShiftUp B)^U)`,
the constant value of `layerInfResLeft (contShiftUp B) (m+2) U`.  It factors as
the sub-quotient change of group `shiftLeftMoveA` followed by the dimension-shift
δ-bridge `shiftLeftMoveB`.  Hypotheses are threaded exactly as
`contShiftUpFiniteShiftLayerNatIso`.  The identification is genuinely only at the
cohomology level; no fake coefficient-level iso is introduced. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
@[implicit_reducible]
noncomputable def contShiftUpFiniteShiftLeftIso (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftLeftObj B (m + 2) U V
      ≅ groupCohomology (Rep.quotientToInvariants (contShiftUp B) (U : Subgroup G)) (m + 2) :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (U : Subgroup G).Normal := U.isNormal'
  shiftLeftMoveA B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G)) V.property m
    ≪≫ shiftLeftMoveB B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G)) V.property m
        V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
        U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen'
        hB h1V h1U

end ContinuousCohomology
