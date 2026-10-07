/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.NakayamaTateNonposResidualASideLeg

/-!
# Genuine A-side clause for the nonpos relative-NT factor glue (`i ≤ 0`)

This module supplies the **genuine A-side reconciliation clause** requested by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-7`, the A-side companion of the
genuine coefficient clause `-3-3-6`.  Together they turn the conclusion of the
genuine deflation naturality primitive `-3-3-5`
(`nakayamaTatePontryaginEquiv_deflationGenuine_naturality`,
`FiniteNakayamaTatePontryaginNatDeflGenuineNat.lean`) into the parent square's RHS
`tau2 = cofinalNonposReducedATransition` in the glue
`cofinalNonposRelativeNTFactor_naturality`
(`NakayamaTateNonposLayerNatural.lean`, parent glue
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3`).

## Why the A-side reuses the landed residual leg

Unlike the C-side (`-3-3-6`), the A-side carries **no `image(ψ)` obstruction**: on
the cofinal trivializing subsystem BOTH endpoints trivialize `A`, so `A^V = A^W = A`
and the induced residual subgroups `N_V = N_W = ⊥` are trivial.  Consequently the
A-side inflation the genuine primitive `-3-3-5` produces at the residual level,
`finiteHeartAInflationCMH q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W) i hi`, is the **same**
inflation the ψ-capped residual clause `-3-3-2` already reconciled with `tau2` (the
ψ-cap on the A-side is vacuous — `ψ_A` is an isomorphism).  The full A-side content
is therefore the landed leg identity `cofinalNonposASideLeg` (`-3-2-2`); this module
only re-solves that identity for `tau2` and packages it in the exact
`tau2 = PontryaginDual.map (finiteHeartAInflationCMH …) ∘ e` form the parent glue
consumes (with `e` the residual A-coefficient reconciliation), so the glue has a
single named lemma to `rw`.

This makes the genuine A-side clause an honest, fully-proved identity (no `sorry`):
its content is entirely carried by the complete `cofinalNonposASideLeg`.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`foundations:inf-res` (Prop. 1.29).

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.
-/

open CategoryTheory CategoryTheory.Limits Rep Opposite
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology
open CFT.ProfiniteCohomology (IsFixedBy)

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

set_option maxHeartbeats 800000 in
-- The statement's `.comp` and the `rw [cofinalNonposASideLeg]` rewrite drive
-- unification through the deeply nested residual double-fixed coefficient carriers
-- (`Rep.quotientToInvariants (Rep.quotientToInvariants A W.obj) N_W` and its `Rep.res q̄` pullback); no transport-API
-- abbreviation shrinks these residual carriers (see ELABORATION.md), so the same
-- `800000` budget the landed residual leg module uses is required here.
/-- **Genuine A-side clause** (`i ≤ 0`, deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-7`).

For a morphism `f : V ⟶ W` of the trivializing subsystem (`V.obj ≤ W.obj`), write
`q̄ = cofinalNonposReducedQuot W.obj V.obj hVW`.  The honest cofinal A-side
transition `cofinalNonposReducedATransition A i hi f` (`tau2`) equals the A-side
inflation dual `PontryaginDual.map (finiteHeartAInflationCMH q̄ (A^W)^{N_W} i hi)`
produced by the genuine deflation primitive `-3-3-5`, precomposed with the residual
A-coefficient reconciliation `e = pontryaginDualLayerCongr (mapIso
(cofinalNonposResACoeffIso …))`.

This is the `tau2`-solved form of the landed A-side leg `cofinalNonposASideLeg`
(`-3-2-2`); it is what the parent glue `-3-3` `rw`s to match `-3-3-5`'s RHS against
the parent square's RHS.  Since the A-side has no `image(ψ)` obstruction, the
genuine A-side inflation coincides with the ψ-capped one, so the content is entirely
carried by `cofinalNonposASideLeg`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, genuine A-side reconciliation clause)
-- blueprint.tex foundations:inf-res (Prop. 1.29)
theorem cofinalNonposGenuineASideClause (i : ℤ) (hi : i ≤ 0)
    {V W : (trivializingProperty A).FullSubcategory} (f : V ⟶ W) :
    letI : (V.obj : Subgroup G).Normal := V.obj.isNormal'
    letI : (W.obj : Subgroup G).Normal := W.obj.isNormal'
    letI : ((V.obj : Subgroup G).map (QuotientGroup.mk' (V.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (V.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G))).Normal :=
      Subgroup.Normal.map (W.obj).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI := neZero_twoSubToNat hi
    cofinalNonposReducedATransition A i hi f
      = MonoidHom.comp (PontryaginDual.map (finiteHeartAInflationCMH
          (cofinalNonposReducedQuot W.obj V.obj (leOfHom ((trivializingProperty A).ι.map f)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W.obj : Subgroup G))
            ((W.obj : Subgroup G).map (QuotientGroup.mk' (W.obj : Subgroup G)))) i hi))
          (pontryaginDualLayerCongr
            ((tateCohomologyFunctor (2 - i)).mapIso
              (cofinalNonposResACoeffIso A W.obj V.obj
                (leOfHom ((trivializingProperty A).ι.map f)) W.property))).toMonoidHom := by
  -- `cofinalNonposASideLeg` states
  --   `PontryaginDual.map (finiteHeartAInflationCMH q̄ (A^W)^{N_W} i hi)
  --      = tau2.comp e.symm.toMonoidHom`  (with `e = pontryaginDualLayerCongr (mapIso ψ)`).
  -- Substituting and using `e.symm.toMonoidHom.comp e.toMonoidHom = id` (structurally,
  -- via `MulEquiv.self_trans_symm`, so no `whnf` of the residual carrier is forced)
  -- collapses the RHS to `tau2`.
  rw [cofinalNonposASideLeg A i hi f, MonoidHom.comp_assoc]
  rw [show ((pontryaginDualLayerCongr
        ((tateCohomologyFunctor (2 - i)).mapIso
          (cofinalNonposResACoeffIso A W.obj V.obj
            (leOfHom ((trivializingProperty A).ι.map f)) W.property))).symm.toMonoidHom).comp
        ((pontryaginDualLayerCongr
          ((tateCohomologyFunctor (2 - i)).mapIso
            (cofinalNonposResACoeffIso A W.obj V.obj
              (leOfHom ((trivializingProperty A).ι.map f)) W.property))).toMonoidHom)
      = MonoidHom.id _ from by
    rw [MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe]
    exact MulEquiv.coe_monoidHom_symm_comp_coe_monoidHom _]
  rw [MonoidHom.comp_id]

end CFT.ClassFormations
