/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeftMatch

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResContShiftFinalNatIso


/-!
# The inflation intertwining square of the two δ-bridge isos

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `B`, and a degree `m`, this module proves that the two dimension-shift
δ-bridge natural isomorphisms

* `contShiftUpFiniteShiftLeftNatIso B (m+2) U`
    : `layerInfResShiftLeft B (m+2) U ≅ layerInfResLeft (contShiftUp B) (m+2) U`
    (the SOURCE-term matching iso), and
* `contShiftUpFiniteShiftLayerNatIso B (m+2) U`
    : `layerInfResMid (contShiftUp B) (m+2) U ≅ layerInfResShiftMid B (m+2) U`
    (the MID/target matching iso),

**intertwine** the two layer inflation natural transformations
`layerInfResShiftInf B (m+2) U` and `layerInfResInf (contShiftUp B) (m+2) U`.  In
the orientation consumed by `CategoryTheory.Limits.kernel.mapIso`
(`f ≫ q.hom = p.hom ≫ f'` with `q = (contShiftUpFiniteShiftLayerNatIso).symm`,
`p = contShiftUpFiniteShiftLeftNatIso`), the commuting square reads

  `layerInfResShiftInf B (m+2) U`
      `≫ (contShiftUpFiniteShiftLayerNatIso B (m+2) U hn hB h1).inv`
    `= (contShiftUpFiniteShiftLeftNatIso B (m+2) U hB h1 h1U).hom`
      `≫ layerInfResInf (contShiftUp B) (m+2) U`.

## The reduction

`contShiftUpInflationIntertwine` is a `NatTrans` equality, so it is checked
per layer via `NatTrans.ext`.  After rewriting the components of both δ-bridge
NatIsos to their per-layer values (the SOURCE component
`contShiftUpFiniteShiftLeftIso` via `NatIso.ofComponents_hom_app`, and the MID
component `contShiftUpFiniteLayerMatchIso` via
`contShiftUpFiniteShiftLayerNatIso_app` together with `NatIso.app`/
`Iso.inv_eq_inv`), the whole square collapses to the single per-layer
inflation-intertwining square `contShiftUpInflationIntertwine_app`: the abstract
inflation `inf` commutes with the dimension-shift connecting map δ that defines
both δ-bridge isos.  That per-layer content — the mathematical crux — is proved
from the two δ-bridge legs (α) `contShiftUpBRHS_inflation_comm` and (β)
`shiftUpFinite_δ_inflation_comm`.

## Faithfulness

Neither inflation natural transformation is weakened, and no fake coefficient
level iso is introduced: the intertwining is stated exactly against the honest
`layerInfResShiftInf` / `layerInfResInf` and the two genuine δ-bridge NatIsos.

- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open TateCohomology (shiftUp)

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (B : Rep.{u, u, u} k G)

-- blueprint.tex foundations:inf-res (Prop. 1.29) — resTopCohomIso⁻¹ = res^Q_⊤
omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Top-subgroup comparison vs. restriction.**  The inverse of the top-subgroup
cohomology comparison `resTopCohomIso` is exactly the restriction map `res^Q_⊤`
to the top subgroup: both are the change-of-group map along the identification
`⊤ ≃* Q`, in opposite directions.  This is the reconciliation lemma that lets the
`resTopCohomIso`-sandwiched connecting map `shiftLeftMoveBRHS` be identified with
the *whole-group* connecting map `groupCohomology.δ` (via `res_comm_δ` at `H = ⊤`). -/
lemma resTopCohomIso_symm_hom_eq {Q : Type u} [Group Q] (M : Rep.{u} k Q) (n : ℕ) :
    (resTopCohomIso M n).symm.hom = TateCohomology.res M ⊤ n := by
  -- `res ≫ rti.hom = 𝟙`: one `map_comp` along `⊤ ↪ Q ≃ ⊤`, whose group leg is `id` and whose
  -- coefficient leg is the identity of `M.V` (`resTopEquivIso_inv_hom_toLinearMap`).
  rw [Iso.symm_hom, eq_comm, ← Iso.comp_hom_eq_id, resTopCohomIso,
    TateCohomology.groupCohomologyIsoOfCompatiblePair_hom, TateCohomology.res,
    ← groupCohomology.map_comp, ← groupCohomology.map_id]
  refine groupCohomology.map_congr (by ext; rfl) ?_ n
  rw [Rep.hom_comp_toLinearMap, TateCohomology.compatResSymmHom_hom_toLinearMap,
    resTopEquivIso_inv_hom_toLinearMap, CategoryTheory.Functor.map_id, LinearMap.id_comp]
  rfl

-- blueprint.tex foundations:dim-shift / foundations:les — shiftLeftMoveBRHS as δ
/-- **The `contShiftUp` δ-bridge is the whole-group invariants-SES connecting
map.**  For a layer `W` (open normal) and degree `m`, the `resTopCohomIso`‑sandwiched
δ-bridge `shiftLeftMoveBRHS` unfolds to the whole-group `G ⧸ W`-cohomology
connecting map `groupCohomology.δ` of the `contShiftUp` invariants short exact sequence
`contShiftUpInvariants_shortExact`.  The two `resTopCohomIso` legs cancel against
the restriction-to-`⊤` comparison via `res_comm_δ` at `H = ⊤`
(`resTopCohomIso_symm_hom_eq`). -/
lemma shiftLeftMoveBRHS_hom_eq {W : Subgroup G} [W.Normal] (m : ℕ)
    (hWc : IsClosed (W : Set G)) (hWopen : IsOpen (W : Set G)) (hB : IsDiscrete B)
    (h1W : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} W.subtype B)))) :
    (shiftLeftMoveBRHS B (U := W) m hWc hWopen hB h1W).hom
      = groupCohomology.δ (contShiftUpInvariants_shortExact B W hWc hB h1W)
          (m + 2) (m + 3) rfl := by
  set hX := contShiftUpInvariants_shortExact B W hWc hB h1W with hXdef
  have hcomm : TateCohomology.res (Rep.quotientToInvariants (contShiftUp B) W) ⊤ (m + 2)
        ≫ (contShiftUpLayerδIso B W hWc hWopen hB h1W ⊤ (m + 1)).hom
      = groupCohomology.δ hX (m + 2) (m + 3) rfl
        ≫ TateCohomology.res (Rep.quotientToInvariants B W) ⊤ (m + 3) :=
    TateCohomology.res_comm_δ hX ⊤ (m + 2) (m + 3) rfl
  have hj : TateCohomology.res (Rep.quotientToInvariants B W) ⊤ (m + 3)
        ≫ (resTopCohomIso (Rep.quotientToInvariants B W) (m + 3)).hom = 𝟙 _ := by
    rw [← resTopCohomIso_symm_hom_eq, Iso.symm_hom, Iso.inv_hom_id]
  rw [shiftLeftMoveBRHS, Iso.trans_hom, Iso.trans_hom, resTopCohomIso_symm_hom_eq]
  -- The statement mixes the `Rep.quotientToInvariants _ W` and
  -- `(Rep.quotientToInvariantsFunctor k W).obj _` spellings (Mathlib has no `_obj` lemma), so the
  -- goal is ill-typed at `.implicit` and `rw [Category.assoc]` cannot match; the closing algebra is
  -- term-mode (statement-level upstream seam, `dashboard/annotations.json` `::upstream::`).
  exact ((congrArg (· ≫ _) hcomm).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) hj).trans (Category.comp_id _))

/-- **δ-bridge leg (α): inflation commutes with the `contShiftUp`-side
dimension-shift δ-bridge `shiftLeftMoveBRHS`.**  For a layer `V ≤ U` (open
normal) and degree `m`, the finite-layer inflation from the `U`-layer to the
`V`-layer (of the continuous shift `contShiftUp B`) followed by the `V`-layer
`contShiftUp` δ-bridge `shiftLeftMoveBRHS` equals the `U`-layer `contShiftUp`
δ-bridge followed by the finite-layer inflation of `B` (in the shifted degree
`m + 3`):

  `inflationMap (contShiftUp B) (V≤U) (m+2) ≫ shiftLeftMoveBRHS(V).hom`
    `= shiftLeftMoveBRHS(U).hom ≫ inflationMap B (V≤U) (m+3)`.

Both `shiftLeftMoveBRHS(V)` and `shiftLeftMoveBRHS(U)` are the same
`resTopCohomIso⁻¹ ≪≫ contShiftUpLayerδIso ≪≫ resTopCohomIso` construction (the
`contShiftUp` invariants-SES connecting iso, `ContinuousInfResContShiftLayerDelta`),
for the groups `G⧸V` resp. `G⧸U`; this leg is exactly the change-of-group
naturality of that δ under the inflation `G⧸V ↠ G⧸U`, i.e.
`TateCohomology.inf_comm_δ` / `map_comm_δ` applied to the `contShiftUp` invariants
SES, reconciled with the `resTopCohomIso` top-subgroup comparison. -/
-- blueprint.tex foundations:dim-shift / foundations:les — inflation ∘ contShiftUp δ-bridge
theorem contShiftUpBRHS_inflation_comm (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    inflationMap (A := contShiftUp.{u, u} B)
          (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) (m + 2)
        ≫ (shiftLeftMoveBRHS B (U := (V.obj.unop : Subgroup G)) m
            V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen' hB h1V).hom
      = (shiftLeftMoveBRHS B (U := (U : Subgroup G)) m
            U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1U).hom
          ≫ inflationMap (A := B)
              (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) (m + 3) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Both δ-bridges are the whole-group `G ⧸ V` resp. `G ⧸ U` invariants-SES
  -- connecting maps (`shiftLeftMoveBRHS_hom_eq`); the square is then exactly the
  -- change-of-group `δ`-naturality of the `contShiftUp` invariants SES under the
  -- inflation `G ⧸ V ↠ G ⧸ U`, with coefficient inclusions `fixedIncl`
  -- (`TateCohomology.map_comm_δ`).
  rw [shiftLeftMoveBRHS_hom_eq, shiftLeftMoveBRHS_hom_eq]
  exact TateCohomology.map_comm_δ
    (QuotientGroup.map (V.obj.unop : Subgroup G) (U : Subgroup G) (MonoidHom.id G)
      (by simpa using (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property)))
    (contShiftUpInvariants_shortExact B (U : Subgroup G) U.toOpenSubgroup.isClosed hB h1U)
    (contShiftUpInvariants_shortExact B (V.obj.unop : Subgroup G)
      V.obj.unop.toOpenSubgroup.isClosed hB h1V)
    (fixedIncl (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property))
    (fixedIncl (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property))
    (fixedIncl (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property))
    (by ext x; rfl) (by ext x; rfl)
    (m + 2) (m + 3) rfl

set_option backward.isDefEq.respectTransparency false in
/-- **δ-bridge leg (β): inflation commutes with the finite `shiftUp`
dimension-shift δ (sub-quotient step + change of group).**  For a layer `V ≤ U`
(open normal) and degree `m`, the shifted layer inflation
`layerInfResShiftInfApp B (m+2) U V = inf (shiftUp (B^V)) (U⧸V) (m+2)` followed by
the finite whole-group `G⧸V` shiftUp δ (packaged here as
`matchIso.inv ≫ shiftLeftMoveBRHS(V).hom`, i.e. the finite side of
`contShiftUpFiniteLayerMatchIso`) equals the sub-quotient finite shiftUp δ-iso
`shiftLeftMoveBLHSStep` followed by the change-of-group `layerInfResLeftIso` and
the finite-layer inflation of `B`:

  `layerInfResShiftInfApp B (m+2) U V ≫ matchIso.inv ≫ shiftLeftMoveBRHS(V).hom`
    `= shiftLeftMoveBLHSStep(V).hom ≫ layerInfResLeftIso(V).hom`
      `≫ inflationMap B (V≤U) (m+3)`.

Note `matchIso.inv ≫ shiftLeftMoveBRHS(V).hom` is exactly the finite `G⧸V`
shiftUp connecting iso `asIso (δ (shiftUpShortComplex_shortExact (B^V)))`
(since `contShiftUpFiniteLayerMatchIso(V) = shiftLeftMoveBRHS(V) ≪≫ (that δ).symm`).
The content is the inflation-commutes-with-δ naturality
(`TateCohomology.inf_comm_δ`) of the finite shiftUp defining SES, restricted to
the layer `U⧸V ⊴ G⧸V`, reconciled with the sub-quotient invariants-SES δ
`shiftLeftMoveBLHSStep` and the change-of-group `layerInfResLeftIso`. -/
-- blueprint.tex foundations:dim-shift / foundations:les — inflation ∘ finite shiftUp δ
theorem shiftUpFinite_δ_inflation_comm (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    layerInfResShiftInfApp B (m + 2) U V
        ≫ (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
            V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
            hB h1V (m + 1)).inv
        ≫ (shiftLeftMoveBRHS B (U := (V.obj.unop : Subgroup G)) m
            V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen' hB h1V).hom
      = (shiftLeftMoveBLHSStep B (V := (V.obj.unop : Subgroup G)) (U := (U : Subgroup G))
              V.property m
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1V h1U).hom
          ≫ (layerInfResLeftIso (A := B) V.property (m + 3)).hom
          ≫ inflationMap (A := B)
              (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) (m + 3) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Step 1.  `matchIso.inv ≫ shiftLeftMoveBRHS(V).hom` collapses to the finite
  -- whole-group `G⧸V` shiftUp connecting map `δ_{B^V}`, through the API of both isos
  -- (`shiftLeftMoveBRHS_hom_eq`, `contShiftUpFiniteLayerMatchIso_hom_comp_δ`) rather than
  -- by unfolding them.
  have hkey : (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hB h1V (m + 1)).inv
        ≫ (shiftLeftMoveBRHS B (U := (V.obj.unop : Subgroup G)) m
            V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen' hB h1V).hom
      = groupCohomology.δ (TateCohomology.shiftUpShortComplex_shortExact
          (Rep.quotientToInvariants B (V.obj.unop : Subgroup G))) (m + 2) (m + 3) rfl := by
    -- `shiftLeftMoveBRHS(V)` is the whole-group connecting map `δ_cs` of the `contShiftUp`
    -- invariants SES (`shiftLeftMoveBRHS_hom_eq`), and `matchIso.hom ≫ δ_{B^V} = δ_cs`
    -- (`contShiftUpFiniteLayerMatchIso_hom_comp_δ`).
    rw [shiftLeftMoveBRHS_hom_eq]
    exact (Iso.inv_comp_eq _).mpr (contShiftUpFiniteLayerMatchIso_hom_comp_δ B
      (V.obj.unop : Subgroup G) V.obj.unop.toOpenSubgroup.isClosed
      V.obj.unop.toOpenSubgroup.isOpen' hB h1V (m + 1)).symm
  -- Apply `hkey` under `layerInfResShiftInfApp ≫ (·)` via `congrArg` (term-mode, to
  -- avoid the instances-transparency motive failure `rw` hits on the `m+1+1`/`m+2`
  -- degree mismatch between `matchIso` and `layerInfResShiftInfApp`).
  refine (congrArg (fun x => layerInfResShiftInfApp B (m + 2) U V ≫ x) hkey).trans ?_
  -- Step 2.  Expose the RHS δ as the connecting map of the sub-quotient invariants
  -- SES `shiftLeftMoveBLHSStepSES` (`shiftLeftMoveBLHSStep_hom`), and rewrite the
  -- change-of-group `layerInfResLeftIso.hom ≫ inflationMap` as the abstract
  -- inflation `inf (B^V) (U⧸V) (m+3)` (`inf_comp_layerInfResLeftIso_inv`).
  rw [shiftLeftMoveBLHSStep_hom]
  have hinf3 : TateCohomology.inf (Rep.quotientToInvariants B (V.obj.unop : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (V.obj.unop : Subgroup G))) (m + 3)
      = (layerInfResLeftIso (A := B) V.property (m + 3)).hom
          ≫ inflationMap (A := B)
              (show (V.obj.unop : Subgroup G) ≤ (U : Subgroup G) from V.property) (m + 3) :=
    (Iso.inv_comp_eq _).mp (inf_comp_layerInfResLeftIso_inv (A := B) V.property (m + 3))
  rw [← hinf3]
  -- Step 3.  The remaining square `inf (shiftUp B^V) (U⧸V) (m+2) ≫ δ_{B^V} =
  -- δ_{(B^V)^{U⧸V}} ≫ inf (B^V) (U⧸V) (m+3)` is exactly the symm of the
  -- inflation-commutes-with-δ naturality `inf_comm_δ` of the finite shiftUp SES of
  -- `B^V` under `U⧸V`-invariants (`layerInfResShiftInfApp` is defeq `inf X₃`).
  exact (TateCohomology.inf_comm_δ (TateCohomology.shiftUpShortComplex_shortExact
      (Rep.quotientToInvariants B (V.obj.unop : Subgroup G)))
      ((U : Subgroup G).map (QuotientGroup.mk' (V.obj.unop : Subgroup G)))
      (shiftLeftMoveBLHSStepSES B V.property m
        V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
        U.toOpenSubgroup.isClosed U.toOpenSubgroup.isOpen' hB h1V h1U)
      (m + 2) (m + 3) rfl).symm

/-- **The per-layer inflation-intertwining square** (the mathematical crux).
For a layer `V ≤ U` (open normal), the source-term δ-bridge component iso
`contShiftUpFiniteShiftLeftIso` followed by the `contShiftUp`-side abstract
inflation `layerInfResInfApp (contShiftUp B)` equals the shifted abstract
inflation `layerInfResShiftInfApp B` followed by the inverse of the coefficient
level layer matching iso `contShiftUpFiniteLayerMatchIso`.  Equivalently: the
abstract inflation `inf` commutes with the dimension-shift connecting map δ that
defines both δ-bridge isos.  This is the per-layer content of the intertwining
square; the naturality/functor-category assembly is machine-checked in
`contShiftUpInflationIntertwine`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
theorem contShiftUpInflationIntertwine_app (m : ℕ) (U : OpenNormalSubgroup G)
    (V : LayerInfResIndexCat U) (hB : IsDiscrete B)
    (h1V : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    (contShiftUpFiniteShiftLeftIso B m U V hB h1V h1U).hom
        ≫ layerInfResInfApp (contShiftUp.{u, u} B) (m + 2) U V
      = layerInfResShiftInfApp B (m + 2) U V
          ≫ (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              hB h1V (m + 1)).inv := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  -- Expose the honest legs of the source-side δ-bridge component
  -- (`contShiftUpFiniteShiftLeftIso_hom_eq`) and rewrite the `contShiftUp`-side
  -- inflation to the finite-layer inflation (`layerInfResInfApp_eq_inflationMap`).
  rw [contShiftUpFiniteShiftLeftIso_hom_eq, layerInfResInfApp_eq_inflationMap]
  -- Cancel the `V`-layer `contShiftUp` δ-bridge `shiftLeftMoveBRHS(V)` (an iso,
  -- hence mono) from the right: it suffices to prove the square precomposed with
  -- its `.hom`.
  rw [← cancel_mono (shiftLeftMoveBRHS B (U := (V.obj.unop : Subgroup G)) m
        V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen' hB h1V).hom]
  simp only [Category.assoc]
  -- On the RHS, `layerInfResShiftInfApp ≫ matchIso.inv ≫ shiftLeftMoveBRHS(V).hom`
  -- is leg (β); on the LHS, `inflationMap_cs ≫ shiftLeftMoveBRHS(V).hom` is leg (α).
  rw [shiftUpFinite_δ_inflation_comm B m U V hB h1V h1U,
    contShiftUpBRHS_inflation_comm B m U V hB h1V h1U,
    Iso.inv_hom_id_assoc]

/-- **The inflation intertwining square of the two δ-bridge isos.**  In the
orientation consumed by `CategoryTheory.Limits.kernel.mapIso`, the shifted layer
inflation `layerInfResShiftInf B (m+2) U` followed by the inverse of the MID
δ-bridge NatIso equals the SOURCE δ-bridge NatIso followed by the `contShiftUp`
side inflation `layerInfResInf (contShiftUp B) (m+2) U`.  Reduced per layer, via
`NatTrans.ext`, to `contShiftUpInflationIntertwine_app`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) / foundations:dim-shift / foundations:les
theorem contShiftUpInflationIntertwine (m : ℕ) (U : OpenNormalSubgroup G)
    (hn : 0 < m + 2) (hB : IsDiscrete B)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype B))))
    (h1U : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} (U : Subgroup G).subtype B)))) :
    layerInfResShiftInf B (m + 2) U
        ≫ (contShiftUpFiniteShiftLayerNatIso B (m + 2) U hn hB h1).inv
      = (contShiftUpFiniteShiftLeftNatIso B m U hB h1 h1U).hom
          ≫ layerInfResInf (contShiftUp.{u, u} B) (m + 2) U := by
  apply NatTrans.ext
  funext V
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- Per-layer inverse of the MID δ-bridge NatIso is the coefficient-level match
  -- iso inverse (`contShiftUpFiniteShiftLayerNatIso_app` + `Iso.inv_eq_inv`).
  have hhom : (contShiftUpFiniteShiftLayerNatIso B (m + 2) U hn hB h1).hom.app V
      = (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hB (h1 V) (m + 1)).hom :=
    contShiftUpFiniteShiftLayerNatIso_app B U (m + 1) hB h1 V
  have hinv : (contShiftUpFiniteShiftLayerNatIso B (m + 2) U hn hB h1).inv.app V
      = (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hB (h1 V) (m + 1)).inv :=
    -- `(nat.app V).hom`/`.inv` are definitionally `nat.hom.app V`/`nat.inv.app V`,
    -- so `Iso.inv_eq_inv` transports the `.hom` agreement `hhom` to the `.inv` level.
    (Iso.inv_eq_inv ((contShiftUpFiniteShiftLayerNatIso B (m + 2) U hn hB h1).app V)
      (contShiftUpFiniteLayerMatchIso B (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hB (h1 V) (m + 1))).mpr hhom
  simp only [NatTrans.comp_app, layerInfResShiftInf_app, layerInfResInf_app]
  -- `rw`, not `simp`: the API lemma is `rfl`, so `simp` would apply it as a `dsimp` step and
  -- leave the unfolding of `contShiftUpFiniteShiftLeftNatIso` in the proof term.
  rw [contShiftUpFiniteShiftLeftNatIso_hom_app]
  -- The goal is now `shiftInfApp ≫ (nat).inv.app V = leftIso.hom ≫ infApp`.
  -- Rewrite the per-layer inverse via `hinv` (term-mode `congrArg` avoids the
  -- instances-transparency motive failure of `rw`), then apply the per-layer
  -- inflation-intertwining square.
  exact (congrArg (fun x => layerInfResShiftInfApp B (m + 2) U V ≫ x) hinv).trans
    (contShiftUpInflationIntertwine_app B m U V hB (h1 V) h1U).symm

end ContinuousCohomology
