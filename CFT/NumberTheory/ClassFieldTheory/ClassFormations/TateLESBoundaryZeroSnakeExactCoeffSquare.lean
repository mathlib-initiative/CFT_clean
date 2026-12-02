/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeExactATargetLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeCoeffCompZero


/-!
# Part 9: the terminal degree-`0` snake ι-square commutation (`comm₂₃`)

Task `class-formations-6-2-4-3-2-3-3-3` (prerequisite for the terminal degree-`0`
snake-model assembly `class-formations-6-2-4-3-2-3-3`).  This module delivers the
ι-square commutation lemma the final `ShortComplex.exact_of_iso` conjugation
consumes as `comm₂₃`:

    unSnakeZeroCoeffLimMap_comm … :
      limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA')
          ≫ (unSnakeTargetALimitReconcileIso …).hom
        = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
              (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
            ≫ unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj

identifying the `J`-level coefficient `β = unSnakeZeroCoeffNatTrans`
(post-composed with the A-side reconcile `τ₃ = unSnakeTargetALimitReconcileIso`)
with the consumer's ι = `unSnakeTargetιLimit` conjugated by the middle cofinality
iso.

## Route (the description's SUGGESTED ROUTE, no heavy `cokernel.desc`)

Both paths realise `i` on the whole-group invariants `(A')^G → A^G` descending to
the degree-`0` quotients.  After post-composing with the proven iso
`layerTateZeroLimitQuotIso A hA` (`… ≅ A^G/N_G A`) and cancelling it (`cancel_mono`),
the two sides simplify (`htau`, `hiota` below, via the
`unSnakeTargetALimitReconcileIso`/`unSnakeTargetιLimit`/`unSnakeTargetLimitLayerIso`
definitions and the degree-`0` full-poset coefficient naturality
`layerTateZeroLimitQuotIso_naturality`) to the core square

    limMap β ≫ cofᴬ ≫ (unSnakeTargetAReconcileIso A hA).hom
      = cofᴬ' ≫ (unSnakeTargetReconcileIso A' …).hom ≫ mapQ(coeffInvariantsMapG A' A i),

which we prove by an element chase over the cofinal index `J`, exactly mirroring
`tateLESQuotZeroTermIso_naturality` (`TateLESQuotZeroLimitIso.lean`): present the
`J`-level classes through the reconcile-diagonal leg laws
(`unSnakeTargetReconcile_cof_inv_π`/`unSnakeTargetAReconcile_cof_inv_π` below),
transport `β` on layer classes through the sealed element lemmas
`unSnakeTargetLayerQuotMap_mk` / `snakeTargetInducedMapA_layerQuotMap_mk`, and
conclude by joint monicity of the `J`-limit projections (`Concrete.limit_ext`).

Per the `-3-2-3-1` / parent AVOID guidance, no per-level
`cokernel.desc`/`cokernel.π_desc` is used on the heavy `unResidualNorm`/`unLayerNorm`
cokernels: only the sealed element lemmas and the concrete quotient presentations.

-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake ι-square commutation, `comm₂₃`, ~7466)
-- blueprint.tex cf:universal-norms-lc (degree-0 coefficient descent on `Θ⁰`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## Diagonal-class characterisations of the two snake-target reconcile isos -/

/-- **Inverse-limit leg law (A'-side snake target).**  `unSnakeTargetInvLimIso.inv`
reads off the `U`-component of a coherent family.  Mirror of
`layerTateZeroFullLimitIso_inv_π`. -/
theorem unSnakeTargetInvLimIso_inv_π_apply (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (U : OpenNormalSubgroup G)
    (z : ↥(unSnakeTargetLimitSub A' A A'' i j hij hexact hmono)) :
    (limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) U).hom
        ((unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv.hom z)
      = z.val U := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (limit.isoLimitCone_inv_π
      ⟨unSnakeTargetLimitCone A' A A'' i j hij hexact hmono,
        unSnakeTargetLimitConeIsLimit A' A A'' i j hij hexact hmono⟩ U)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- **Inverse-limit leg law (A-side snake target).**  `unSnakeTargetAInvLimIso.inv`
reads off the `U`-component of a coherent family. -/
theorem unSnakeTargetAInvLimIso_inv_π (A : Rep k G) (U : OpenNormalSubgroup G)
    (z : ↥(unSnakeTargetALimitSub A)) :
    (limit.π (unSnakeTargetADiagram A) U).hom
        ((unSnakeTargetAInvLimIso A).inv.hom z)
      = z.val U := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (limit.isoLimitCone_inv_π
      ⟨unSnakeTargetALimitCone A, unSnakeTargetALimitConeIsLimit A⟩ U)
  simp only [ModuleCat.hom_comp] at h
  exact h

/-- **Diagonal compatibility of the A-side universal-norm quotient equivalence.**
`unSnakeTargetALinearQuotEquiv` sends the diagonal family of `d` back to `[d]`. -/
theorem unSnakeTargetALinearQuotEquiv_diag (A : Rep k G) (hA : IsLevelCompact A)
    (d : invariants A.ρ) :
    unSnakeTargetALinearQuotEquiv A hA (unSnakeTargetADiagLinear A d)
      = Submodule.Quotient.mk d := by
  rw [unSnakeTargetALinearQuotEquiv, LinearEquiv.trans_apply]
  rw [show ((unSnakeTargetADiagLinear A).quotKerEquivOfSurjective
        (unSnakeTargetADiagLinear_surjective A hA)).symm (unSnakeTargetADiagLinear A d)
        = Submodule.Quotient.mk d from by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]]
  rw [Submodule.quotEquivOfEq_mk]

/-! ## The cofinality + reconcile inv-leg laws over the cofinal index `J` -/

/-- **A'-side reconcile inv-leg over `J`.**  Reading the `J`-projection at `V` of
the class `[c]` pulled back through the cofinality iso and the A'-side reconcile
`unSnakeTargetReconcileIso` gives the honest layer class
`[c]_{V.obj} = cokernel.π (unResidualNorm … V.obj) c`.  Mirror of
`tateLESQuotZeroTermIso_inv_π`. -/
theorem unSnakeTargetReconcile_cof_inv_π (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    [(unNormImageSurjProperty A A'' j).ι.Initial]
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) (c : invariants A'.ρ) :
    (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
          unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V).hom
        ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv.hom
          ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
            (Submodule.Quotient.mk c)))
      = (cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono V.obj))).hom c := by
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙
            unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V
      = limit.π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)
      (unNormImageSurjProperty A A'' j).ι V
  have hsymm : (unSnakeTargetLinearQuotEquiv A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).symm
        (Submodule.Quotient.mk c)
      = unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c := by
    rw [LinearEquiv.symm_apply_eq, unSnakeTargetLinearQuotEquiv_diag]
  have hz : (unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
        (Submodule.Quotient.mk c)
      = (unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv.hom
          (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c) := by
    rw [unSnakeTargetReconcileIso]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, hsymm]
  rw [hz]
  have e1 := congrArg (fun m => ModuleCat.Hom.hom m
      ((unSnakeTargetInvLimIso A' A A'' i j hij hexact hmono).inv.hom
        (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c))) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  exact (e1.trans (unSnakeTargetInvLimIso_inv_π_apply A' A A'' i j hij hexact hmono V.obj
    (unSnakeTargetDiagLinear A' A A'' i j hij hexact hmono c))).trans
    (unSnakeTargetDiagLinear_apply A' A A'' i j hij hexact hmono c V.obj)

/-- **A-side reconcile inv-leg over `J`.**  Reading the `J`-projection at `V` of
the class `[d]` pulled back through the cofinality iso and the A-side reconcile
`unSnakeTargetAReconcileIso` gives the honest `\UN`-layer class
`[d]_{V.obj} = cokernel.π (unLayerNorm A V.obj) d`. -/
theorem unSnakeTargetAReconcile_cof_inv_π (A A'' : Rep k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A)
    [(unNormImageSurjProperty A A'' j).ι.Initial]
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) (d : invariants A.ρ) :
    (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A) V).hom
        ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetADiagram A)).inv.hom
          ((unSnakeTargetAReconcileIso A hA).inv.hom (Submodule.Quotient.mk d)))
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A V.obj))).hom d := by
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetADiagram A)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A) V
      = limit.π (unSnakeTargetADiagram A) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (unSnakeTargetADiagram A) (unNormImageSurjProperty A A'' j).ι V
  have hsymm : (unSnakeTargetALinearQuotEquiv A hA).symm (Submodule.Quotient.mk d)
      = unSnakeTargetADiagLinear A d := by
    rw [LinearEquiv.symm_apply_eq, unSnakeTargetALinearQuotEquiv_diag]
  have hz : (unSnakeTargetAReconcileIso A hA).inv.hom (Submodule.Quotient.mk d)
      = (unSnakeTargetAInvLimIso A).inv.hom (unSnakeTargetADiagLinear A d) := by
    rw [unSnakeTargetAReconcileIso]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, hsymm]
  rw [hz]
  have e1 := congrArg (fun m => ModuleCat.Hom.hom m
      ((unSnakeTargetAInvLimIso A).inv.hom (unSnakeTargetADiagLinear A d))) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  exact (e1.trans (unSnakeTargetAInvLimIso_inv_π A V.obj (unSnakeTargetADiagLinear A d))).trans
    (unSnakeTargetADiagLinear_apply A d V.obj)

/-- **The coefficient `limMap β` on pulled-back classes.**  Over the cofinal index `J`,
`limMap β` sends the A'-side pull-back of the class `[c]` (through the A'-side reconcile
`unSnakeTargetReconcileIso` and the cofinality iso) to the A-side pull-back of
`[coeffInvariantsMapG A' A i c]`.  Proved by joint monicity of the `J`-limit projections
(`Concrete.limit_ext`) from the two reconcile inv-leg laws and the sealed layer element
lemma `snakeTargetInducedMapA_layerQuotMap_mk`; extracted from `unSnakeZeroCoeffLimMap_comm`. -/
-- blueprint.tex cf:tate-les-lc(i) (degree-0 coefficient `β` on constant layer classes)
theorem unSnakeZeroCoeffLimMap_reconcile_inv (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    [(unNormImageSurjProperty A A'' j).ι.Initial] (c : invariants A'.ρ) :
    (limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA')).hom
        ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv.hom
          ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
            (Submodule.Quotient.mk c)))
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetADiagram A)).inv.hom
          ((unSnakeTargetAReconcileIso A hA).inv.hom
            (Submodule.Quotient.mk (coeffInvariantsMapG A' A i c))) := by
  apply Limits.Concrete.limit_ext
    ((unNormImageSurjProperty A A'' j).ι ⋙ unSnakeTargetADiagram A)
  intro V
  have hlim := congrArg (fun m => ModuleCat.Hom.hom m
      ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv.hom
        ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
          (Submodule.Quotient.mk c))))
    (limMap_π (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA') V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hlim
  -- `β.app V` on the layer class `[c]_V`: present it through the layer projection
  -- (`unSnakeTargetLayerQuotMap_mk`) and apply the sealed element lemma.
  have hbeta : (ModuleCat.Hom.hom
        ((unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA').app V))
        ((cokernel.π (ModuleCat.ofHom
          (unResidualNorm A' A A'' i j hij hexact hmono V.obj))).hom c)
      = (cokernel.π (ModuleCat.ofHom (unLayerNorm A V.obj))).hom
          (coeffInvariantsMapG A' A i c) := by
    rw [← unSnakeTargetLayerQuotMap_mk A' A A'' i j hij hexact hmono hA' V.obj c]
    exact snakeTargetInducedMapA_layerQuotMap_mk A' A A'' i j hij hexact hmono hA' V.obj V.property
        c
  rw [hlim, unSnakeTargetReconcile_cof_inv_π A' A A'' i j hij hexact hmono hA' hA hA'' hi hj V c,
    hbeta, unSnakeTargetAReconcile_cof_inv_π A A'' j hA V (coeffInvariantsMapG A' A i c)]

/-! ## The terminal degree-`0` snake ι-square commutation (`comm₂₃`) -/

/-- **The terminal degree-`0` snake ι-square commutation (`comm₂₃`).**  Identifies
the `J`-level coefficient `limMap β` (post-composed with the A-side reconcile `τ₃`)
with the consumer's ι = `unSnakeTargetιLimit` conjugated by the middle cofinality
iso.  Both realise `i` on the whole-group invariants `(A')^G → A^G` descending to
the degree-`0` quotients.  Consumed by `class-formations-6-2-4-3-2-3-3` as `comm₂₃`
of the final ShortComplex iso. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake ι-square commutation, `comm₂₃`, ~7466)
-- Long proof (≈60 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Mostly: two iso-cancellation identities (`hiota`, `htau`), the
--   element chase through `cancel_mono`, and recovering `z` as the pull-back of a class `[c]`.
-- * General lemma to extract, or a construction to fix?  Extracted: the per-layer chase of
--   `limMap β` on pulled-back classes is `unSnakeZeroCoeffLimMap_reconcile_inv` (was ≈25 lines
--   inline).  The constructions are fine (all wrappers involved are tagged).
-- * Strategy suboptimal or circular?  Neither: it is the route of the module docstring.
theorem unSnakeZeroCoeffLimMap_comm (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (h : UNSurjHyp A A'' j) :
    haveI := unNormImageSurjProperty_ι_initial A A'' j h
    limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA')
        ≫ (unSnakeTargetALimitReconcileIso A' A A'' i j hij hexact hmono
            hA' hA hA'' hi hj h).hom
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom
          ≫ unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- The consumer's iota, post-composed with the reconcile iso `layerTateZeroLimitQuotIso A hA`,
  -- is the A'-side reconcile followed by the concrete quotient map `mapQ` (coefficient
  -- naturality `layerTateZeroLimitQuotIso_naturality`).
  have hiota : unSnakeTargetιLimit A' A A'' i j hij hexact hmono hA' hA hA'' hi hj
        ≫ (layerTateZeroLimitQuotIso A hA).hom
      = (unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom
        ≫ ModuleCat.ofHom (Submodule.mapQ
            ((universalNorms A').comap (invariants A'.ρ).subtype)
            ((universalNorms A).comap (invariants A.ρ).subtype)
            (coeffInvariantsMapG A' A i)
            (coeffInvariantsMapG_universalNorms_comap_le A' A i)) := by
    rw [unSnakeTargetιLimit, unSnakeTargetLimitLayerIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [layerTateZeroLimitQuotIso_naturality A' A i hA' hA]
  -- The A-side snake-target reconcile, post-composed with the same iso, is the
  -- middle cofinality iso followed by the A-side reconcile (the `Q.inv ≫ Q.hom` cancels).
  have htau : (unSnakeTargetALimitReconcileIso A' A A'' i j hij hexact hmono
          hA' hA hA'' hi hj h).hom
        ≫ (layerTateZeroLimitQuotIso A hA).hom
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetADiagram A)).hom
        ≫ (unSnakeTargetAReconcileIso A hA).hom := by
    rw [unSnakeTargetALimitReconcileIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Post-compose with `layerTateZeroLimitQuotIso A hA` (iso, mono) and chase elements
  -- (avoiding categorical reassociation across the `unSnakeTargetLimit`/`limit` alias).
  rw [← cancel_mono (layerTateZeroLimitQuotIso A hA).hom]
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have eL := congrArg (fun m => ModuleCat.Hom.hom m
      ((limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA')).hom z)) htau
  have eR := congrArg (fun m => ModuleCat.Hom.hom m
      ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom.hom z)) hiota
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at eL eR
  rw [eL]
  rw [eR]
  -- The core square, proved element-wise over the cofinal index `J`.
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _
    ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).hom.hom
      ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
          (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).hom.hom z))
  -- Recover `z` as the pull-back of the class `[c]`.
  have hz_eq : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (unSnakeTargetDiagram A' A A'' i j hij hexact hmono)).inv.hom
      ((unSnakeTargetReconcileIso A' A A'' i j hij hexact hmono hA' hA hA'' hi hj).inv.hom
        (Submodule.Quotient.mk c)) = z := by
    rw [hc, ModuleCat.inv_hom_apply, ModuleCat.inv_hom_apply]
  -- `limMap β z` is the A-side pull-back of `[coeffInvariantsMapG A' A i c]`.
  have key : (limMap (unSnakeZeroCoeffNatTrans A' A A'' i j hij hexact hmono hA')).hom z
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (unSnakeTargetADiagram A)).inv.hom
          ((unSnakeTargetAReconcileIso A hA).inv.hom
            (Submodule.Quotient.mk (coeffInvariantsMapG A' A i c))) := by
    rw [← hz_eq]
    exact unSnakeZeroCoeffLimMap_reconcile_inv A' A A'' i j hij hexact hmono hA' hA hA'' hi hj c
  -- Assemble: both sides equal `[coeffInvariantsMapG A' A i c]`.
  rw [key, ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]
  rw [← hc, ModuleCat.hom_ofHom, Submodule.mapQ_apply]

end ClassFieldTheory
