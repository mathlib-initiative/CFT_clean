/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousInfResContShiftLayerDeltaNat
import CFT.ProfiniteCohomology.ContinuousInfResShiftLayerDeltaNat
import CFT.ProfiniteCohomology.ContinuousInfResContShiftLayerDelta
import CFT.Foundations.CohomologyGroupIso

/-!
# The final continuous-shift ↔ finite-shift layer natural isomorphism

For an open normal subgroup `U ⊴ G` of a profinite group `G`, a discrete
`G`-module `A`, and a degree `0 < n`, this module assembles the **deliverable
natural isomorphism** over the layer index category `LayerInfResIndexCat U`

  `layerInfResMid (contShiftUp A) n U  ≅  layerInfResShiftMid A n U`

i.e. `(V ↦ Hⁿ(G ⧸ V, (contShiftUp A)^V))  ≅  (V ↦ Hⁿ(G ⧸ V, shiftUp (A^V)))`,
constructed as the composite through the **common target**
`layerInfResMid A (n+1) U` `= (V ↦ Hⁿ⁺¹(G ⧸ V, A^V))`:

  step 2  `contShiftUpLayerδNatIso`
    : `layerInfResMid (contShiftUp A) n U ≅ layerInfResMid A (n+1) U`
  ≪≫ (step 3)⁻¹  `(layerInfResShiftδNatIso).symm`
    : `layerInfResMid A (n+1) U ≅ layerInfResShiftMid A n U`.

This is **step 4** (final assembly, task `-4-3-2-4`) of the δ-naturality half
`-4-3-2` and the deliverable of the grandparent `-4-3`.

## Per-layer verification

The theorem `contShiftUpFiniteShiftLayerNatIso_app` verifies that the per-layer
component of this natural isomorphism agrees, on the nose, with the coefficient
level layer matching iso `contShiftUpFiniteLayerMatchIso`
(`ContinuousInfResContShiftLayerDelta.lean`).  Both go through the whole-group
cohomology `Hⁿ⁺¹(G ⧸ V, A^V)`; the reconciliation of the two connecting maps —
the whole-group `δ` used per layer in steps 2/3 versus the `Rep.res ⊤`-flavoured
`δ` of `contShiftUpLayerδIso` inside `contShiftUpFiniteLayerMatchIso` — is the
δ-naturality of the top-subgroup comparison isomorphism `resTopCohomIso`
(`resTopCohom_δ_naturality`), an instance of the general
`CFT.Foundations.map_comm_δ` along the group isomorphism
`Subgroup.topEquiv : (⊤ : Subgroup (G ⧸ V)) ≃* (G ⧸ V)` with the identity
coefficient comparison.

## Main definitions

* `resTopCohom_δ_naturality` — δ-naturality of `resTopCohomIso` (top-subgroup
  cohomology comparison) along a short exact sequence.
* `contShiftUpFiniteShiftLayerNatIso` — the deliverable layer natural
  isomorphism `layerInfResMid (contShiftUp A) n U ≅ layerInfResShiftMid A n U`.
* `contShiftUpFiniteShiftLayerNatIso_app` — its per-layer component agrees with
  `contShiftUpFiniteLayerMatchIso`.

-- blueprint.tex foundations:les / foundations:dim-shift / foundations:inf-res (Prop. 1.29)
-/

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

/-! ## δ-naturality of the top-subgroup cohomology comparison -/

/-- **δ-naturality of the top-subgroup cohomology comparison `resTopCohomIso`.**
For a group `Q`, a short exact sequence `S` of `Rep.{u} k Q`-modules and its
restriction to the top subgroup `⊤ ≤ Q` (which is exact), the top-subgroup
comparison isomorphism `resTopCohomIso` commutes with the connecting maps `δ`:

```
Hⁱ(⊤, S.X₃|_⊤) --δ_⊤--> Hʲ(⊤, S.X₁|_⊤)
   | rti (X₃)               | rti (X₁)
Hⁱ(Q, S.X₃) -----δ_Q-----> Hʲ(Q, S.X₁)
```

This is `CFT.Foundations.map_comm_δ` along the group isomorphism
`Subgroup.topEquiv.symm : Q →* ⊤`, whose induced cohomology map is exactly
`resTopCohomIso` (`groupCohomologyIsoOfCompatiblePair_hom`), with the identity
compatible coefficient morphisms `compatResSymmHom topEquiv (Iso.refl _)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — δ-naturality of the top-subgroup comparison
theorem resTopCohom_δ_naturality {k Q : Type u} [CommRing k] [Group Q]
    {S : ShortComplex (Rep.{u} k Q)} (hS : S.ShortExact) (i j : ℕ) (hij : i + 1 = j) :
    (resTopCohomIso S.X₃ i).hom ≫ groupCohomology.δ hS i j hij
      = groupCohomology.δ (hS.map_of_exact (Rep.resFunctor (⊤ : Subgroup Q).subtype)) i j hij
        ≫ (resTopCohomIso S.X₁ j).hom := by
  rw [resTopCohomIso, resTopCohomIso,
    CFT.Foundations.groupCohomologyIsoOfCompatiblePair_hom,
    CFT.Foundations.groupCohomologyIsoOfCompatiblePair_hom]
  exact CFT.Foundations.map_comm_δ (Subgroup.topEquiv (G := Q)).symm.toMonoidHom
    (hS.map_of_exact (Rep.resFunctor (⊤ : Subgroup Q).subtype)) hS
    (CFT.Foundations.compatResSymmHom Subgroup.topEquiv (Iso.refl _))
    (CFT.Foundations.compatResSymmHom Subgroup.topEquiv (Iso.refl _))
    (CFT.Foundations.compatResSymmHom Subgroup.topEquiv (Iso.refl _))
    (by apply Rep.hom_ext; ext x; rfl)
    (by apply Rep.hom_ext; ext x; rfl)
    i j hij

open CFT.Foundations (shiftUpShortComplex_shortExact shiftUp shiftUp_δ_G_iso)

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep.{u, u, u} k G) (n : ℕ) (U : OpenNormalSubgroup G)

/-! ## Component lemmas of the two connecting maps -/

/-- The forward map of the `Rep.res ⊤`-flavoured layer connecting iso
`contShiftUpLayerδIso` is (by construction) the connecting map `δ` of the
top-subgroup-restricted layer invariants SES.  Holds by `rfl`. -/
theorem contShiftUpLayerδIso_hom (B : Rep.{u, u, u} k G) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hVopen : IsOpen (V : Set G)) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (H : Subgroup (G ⧸ V)) (m : ℕ) :
    (contShiftUpLayerδIso B V hVc hVopen hB h1 H m).hom
      = groupCohomology.δ ((contShiftUpInvariants_shortExact B V hVc hB h1).map_of_exact
          (Rep.resFunctor H.subtype)) (m + 1) (m + 2) rfl :=
  rfl

/-- **δ-naturality of the top-subgroup comparison for the layer invariants SES.**
The specialization of `resTopCohom_δ_naturality` to the layer-`V` invariants SES
`0 → B^V → (contInd B)^V → (contShiftUp B)^V → 0`, with the source/target objects
written in the `Rep.quotientToInvariants` form matching `contShiftUpFiniteLayerMatchIso`.  Proved
by the general `resTopCohom_δ_naturality` (whose `S.X₃`/`S.X₁` are definitionally
`Rep.quotientToInvariants (contShiftUp B) V` / `Rep.quotientToInvariants B V`). -/
theorem contShiftUp_resTop_δ (B : Rep.{u, u, u} k G) (V : Subgroup G) [V.Normal]
    (hVc : IsClosed (V : Set G)) (hB : IsDiscrete B)
    (h1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res.{u} V.subtype B))))
    (p q : ℕ) (hpq : p + 1 = q) :
    (resTopCohomIso (Rep.quotientToInvariants (contShiftUp B) V) p).hom
        ≫ groupCohomology.δ (contShiftUpInvariants_shortExact B V hVc hB h1) p q hpq
      = groupCohomology.δ ((contShiftUpInvariants_shortExact B V hVc hB h1).map_of_exact
            (Rep.resFunctor (⊤ : Subgroup (G ⧸ V)).subtype)) p q hpq
        ≫ (resTopCohomIso (Rep.quotientToInvariants B V) q).hom :=
  resTopCohom_δ_naturality (contShiftUpInvariants_shortExact B V hVc hB h1) p q hpq

/-! ## The deliverable layer natural isomorphism -/

/-- **The final continuous-shift ↔ finite-shift layer natural isomorphism**
(deliverable step 4, task `-4-3-2-4`; deliverable of the grandparent `-4-3`).
For `0 < n`, the natural isomorphism over `LayerInfResIndexCat U`

  `layerInfResMid (contShiftUp A) n U  ≅  layerInfResShiftMid A n U`,

the composite of the contShiftUp-side layer connecting iso `contShiftUpLayerδNatIso`
(step 2) with the inverse of the finite-shift layer connecting iso
`layerInfResShiftδNatIso` (step 3), both through the common target
`layerInfResMid A (n+1) U`.  No new hypotheses on `A`; `h1` (layer
`H¹_cont(V, res A) = 0`) is threaded exactly as
`contShiftUpInvariants_shortExact` threads it. -/
-- blueprint.tex foundations:les / foundations:dim-shift — final layer NatIso
noncomputable def contShiftUpFiniteShiftLayerNatIso (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    layerInfResMid (contShiftUp.{u, u} A) n U ≅ layerInfResShiftMid A n U :=
  contShiftUpLayerδNatIso A n U hn hA h1 ≪≫ (layerInfResShiftδNatIso A n U hn).symm

@[simp]
theorem contShiftUpLayerδNatIso_hom (hn : 0 < n) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A)))) :
    (contShiftUpLayerδNatIso A n U hn hA h1).hom = contShiftUpLayerδNatTrans A n U hA h1 :=
  rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] in
@[simp]
theorem layerInfResShiftδNatIso_hom (hn : 0 < n) :
    (layerInfResShiftδNatIso A n U hn).hom = layerInfResShiftδNatTrans A n U :=
  rfl

/-- **Per-layer verification** (deliverable step 4, verification clause).  The
component of the final layer natural isomorphism
`contShiftUpFiniteShiftLayerNatIso` at a layer `V ≤ U` agrees, on the nose, with
the coefficient-level layer matching iso `contShiftUpFiniteLayerMatchIso`
(`ContinuousInfResContShiftLayerDelta.lean`).

Both maps go through the whole-group cohomology `Hⁿ⁺¹(G ⧸ V, A^V)`.  The component
of the assembled NatIso is `δ_cs ≫ (les_δ_shift)⁻¹`, where `δ_cs` is the
whole-group connecting map of the layer invariants SES
`0 → A^V → (contInd A)^V → (contShiftUp A)^V → 0` and `les_δ_shift` is the
whole-group finite dimension-shift `δ` of `A^V`; the matching iso composes the
`Rep.res ⊤`-flavoured connecting map `contShiftUpLayerδIso` through the
top-subgroup comparison `resTopCohomIso` and the same `(les_δ_shift)⁻¹`.  The two
agree by the δ-naturality of `resTopCohomIso` (`resTopCohom_δ_naturality`): the
whole-group `δ_cs` equals `rti⁻¹ ≫ δ_cs^⊤ ≫ rti`.  The statement is at degree
`j + 1` (positive), the `n ≥ 1` range of both isomorphisms. -/
-- blueprint.tex foundations:les / foundations:dim-shift / foundations:inf-res — per-layer match
theorem contShiftUpFiniteShiftLayerNatIso_app (j : ℕ) (hA : IsDiscrete A)
    (h1 : ∀ V : LayerInfResIndexCat U,
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res.{u} (V.obj.unop : Subgroup G).subtype A))))
    (V : LayerInfResIndexCat U) :
    (contShiftUpFiniteShiftLayerNatIso A (j + 1) U (Nat.succ_pos j) hA h1).hom.app V
      = (contShiftUpFiniteLayerMatchIso A (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hA (h1 V) j).hom := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- The finite dimension-shift `δ` of `A^V`; an iso in this degree.  Typed via
  -- `groupCohomology` (rather than the `cohomology`/`shiftUpShortComplex.Xᵢ`
  -- flavour of `les_δ`) so that composing it with `resTopCohomIso` — which is
  -- `groupCohomology`-typed — exposes no reducibility seam.
  set d : groupCohomology (shiftUp (Rep.quotientToInvariants A (V.obj.unop : Subgroup G))) (j + 1)
      ⟶ groupCohomology (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (j + 2) :=
    groupCohomology.δ
      (shiftUpShortComplex_shortExact (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)))
      (j + 1) (j + 2) rfl with d_def
  have hdiso : IsIso d :=
    shiftUp_δ_G_iso (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (j + 1) (Nat.succ_pos j)
  -- The whole-group layer connecting map (component of steps 2/3).
  set δcs := groupCohomology.δ (contShiftUpInvariants_shortExact A (V.obj.unop : Subgroup G)
    V.obj.unop.toOpenSubgroup.isClosed hA (h1 V)) (j + 1) (j + 2) rfl with δcs_def
  -- Prefix identity: the whole-group connecting map equals the `Rep.res ⊤`
  -- connecting map conjugated by the top-subgroup comparison
  -- (δ-naturality of `resTopCohomIso`, `contShiftUp_resTop_δ`).
  have hpre : δcs
      = (resTopCohomIso
          (Rep.quotientToInvariants (contShiftUp A) (V.obj.unop : Subgroup G)) (j + 1)).inv
        ≫ (contShiftUpLayerδIso A (V.obj.unop : Subgroup G)
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              hA (h1 V) ⊤ j).hom
          ≫ (resTopCohomIso
              (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (j + 2)).hom := by
    rw [δcs_def, contShiftUpLayerδIso_hom]
    refine (Iso.eq_inv_comp _).mpr ?_
    exact contShiftUp_resTop_δ A (V.obj.unop : Subgroup G)
      V.obj.unop.toOpenSubgroup.isClosed hA (h1 V) (j + 1) (j + 2) rfl
  -- Cancel the common iso `d` on the right: prove both components compose with
  -- `d` to the same whole-group connecting map `δcs`.
  have hL : (contShiftUpFiniteShiftLayerNatIso A (j + 1) U (Nat.succ_pos j) hA h1).hom.app V
        ≫ d = δcs := by
    have hcomp : (contShiftUpFiniteShiftLayerNatIso A (j + 1) U (Nat.succ_pos j) hA h1).hom
          ≫ (layerInfResShiftδNatIso A (j + 1) U (Nat.succ_pos j)).hom
        = (contShiftUpLayerδNatIso A (j + 1) U (Nat.succ_pos j) hA h1).hom := by
      rw [contShiftUpFiniteShiftLayerNatIso, Iso.trans_hom, Category.assoc,
        Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    have happ := congrArg (fun t => NatTrans.app t V) hcomp
    simp only [NatTrans.comp_app, contShiftUpLayerδNatIso_hom, layerInfResShiftδNatIso_hom,
      layerInfResShiftδNatTrans_app, contShiftUpLayerδNatTrans_app] at happ
    exact happ
  -- For the matching-iso side: `matchIso.hom` is *definitionally* (unfolding
  -- `Iso.trans`/`Iso.symm`/`asIso`, all `rfl`) `rti_src.inv ≫ layerδIso.hom ≫
  -- rti_tgt.hom ≫ (asIso d).inv`; composing with `d` cancels the last factor,
  -- leaving the prefix `= δcs` by `hpre`.  Everything here is `groupCohomology`-
  -- typed, so no reducibility seam arises; `exact step` bridges to `matchIso.hom`
  -- by defeq.
  have hend : (@asIso _ _ _ _ d hdiso).inv ≫ d = 𝟙 _ :=
    (@asIso _ _ _ _ d hdiso).inv_hom_id
  have step :
      ((resTopCohomIso
          (Rep.quotientToInvariants (contShiftUp A) (V.obj.unop : Subgroup G)) (j + 1)).inv
        ≫ (contShiftUpLayerδIso A (V.obj.unop : Subgroup G)
              V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
              hA (h1 V) ⊤ j).hom
          ≫ (resTopCohomIso (Rep.quotientToInvariants A (V.obj.unop : Subgroup G)) (j + 2)).hom
            ≫ (@asIso _ _ _ _ d hdiso).inv) ≫ d = δcs := by
    simp only [Category.assoc]
    rw [hend, Category.comp_id]
    exact hpre.symm
  have hR : (contShiftUpFiniteLayerMatchIso A (V.obj.unop : Subgroup G)
          V.obj.unop.toOpenSubgroup.isClosed V.obj.unop.toOpenSubgroup.isOpen'
          hA (h1 V) j).hom ≫ d = δcs := step
  exact (cancel_mono d).mp (hL.trans hR.symm)

end CFT.ProfiniteCohomology
